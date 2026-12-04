// ef.cpp -- exact solver for OEIS A101877 sub-problems ("option-list branch and bound").
//
//   ef witness|prove TARGET K [out=PREFIX] [threads=T] [tlimit=SECONDS] [options...]
//
// Decides whether some S subset of [1..K] (mode witness: with K in S) has sum_{x in S} 1/x = TARGET
// (TARGET = integer n or a/b).  Output: FOUND (with S, re-verified exactly), NONE (exhaustive proof),
// or UNDECIDED (time limit; the open nodes are written to PREFIX.ckpt and the next call resumes).
//
// Every reduction below keeps at least one solution whenever a solution exists; see NOTES.md.
//  A. Element-level Lagrangian bound + reduced-cost fixing on the full problem (as a101877_v2).
//  B. Compact model on the elements left free by A.  Blocks (one per prime) are either
//       DP blocks   : exact residue DP over the free multiples of p, or
//       list blocks : an explicit list of all "options" (subsets of the free multiples of p with the
//                     right residue) whose block cost is within the current gap of the block optimum.
//     Options of a list block that differ only in elements private to the block (no other list block
//     contains them) and have exactly equal reciprocal sum are interchangeable; one is kept.
//  C. Branch and bound on elements with the Lagrangian bound of the compact model, regret filtering of
//     options and elements, and propagation between list blocks.
#include "core.h"
#include <omp.h>
#include <cmath>
#include <map>
#include <thread>
#include <mutex>
#include <atomic>
#include <condition_variable>
#include <sys/resource.h>
#include <sys/time.h>

static int THREADS=4;
static double TLIMIT=1e18;
static std::string PREFIX="";
static bool needK=false;
static int ROOTIT=6000, NODEIT=60, REIT=25, MAXROUNDS=4, STALL=30;
static size_t LISTCAP=3000;
static int VERBOSE=1;
static int NOCANON=0, NOLIST=0, NOJOIN=0, ROOTROUNDS=12, DIAG=0;
static double JOINFACTOR=1.0; static size_t JOINCAP=60000, JOINADD=16;

// ================================================================ Phase A (full element model)
static std::vector<Scratch> scrA;
static std::vector<int> orderA;
struct EvalA { i64 LB; bool infeasible; std::vector<char> used; std::vector<i64> val; };
static void evalAllA(const std::vector<i64>& lam,const std::vector<signed char>& fix,EvalA& ev,std::vector<i64>* pin,std::vector<i64>* pout){
    ev.used.resize(NSLOT); ev.val.assign(B.size(),0);
    #pragma omp parallel for schedule(dynamic,1) num_threads(THREADS)
    for(size_t ii=0;ii<B.size();++ii){
        int i=orderA[ii]; const Blk& b=B[i];
        ev.val[i]=blockDP(b,&lam[b.slotBase],fix.data(),&ev.used[b.slotBase], pin? &(*pin)[b.slotBase]:nullptr, pout? &(*pout)[b.slotBase]:nullptr, scrA[omp_get_thread_num()]);
    }
    ev.LB=0; ev.infeasible=false;
    for(size_t i=0;i<B.size();++i){ if(ev.val[i]>=INF) ev.infeasible=true; else ev.LB+=ev.val[i]; }
}
static bool consistentA(const EvalA& ev){
    for(int x=2;x<=K;++x){ auto& sl=slots[x]; if(sl.size()<2) continue; int su=0; for(auto s: sl) su+=ev.used[B[s.first].slotBase+s.second]; if(su!=0 && su!=(int)sl.size()) return false; }
    return true;
}
// Polyak subgradient with adaptive target (as in a101877_v2)
static i64 optimizeA(std::vector<i64>& lam,const std::vector<signed char>& fix,int iters,EvalA& best,bool& cons){
    EvalA ev; i64 bestLB=-INF; std::vector<i64> bestLam=lam; cons=false;
    i64 delta=0; int noImp=0;
    for(int it=0; it<iters; ++it){
        evalAllA(lam,fix,ev,nullptr,nullptr);
        if(ev.infeasible){ best=ev; best.infeasible=true; return INF; }
        bool c=consistentA(ev);
        if(ev.LB>bestLB){ bestLB=ev.LB; bestLam=lam; best=ev; cons=c; noImp=0; } else ++noImp;
        if(ev.LB>Dhi || c) break;
        if(delta==0){ delta=(Dhi-ev.LB)/2+1; }
        if(noImp>0 && noImp%STALL==0){ delta=delta/2+1; if(delta<1024) break; }
        i128 target=(i128)bestLB+delta, gg=0;
        std::vector<std::pair<size_t,int>> gs;
        for(int x=2;x<=K;++x){
            auto& sl=slots[x]; int k=sl.size(); if(k<2 || fix[x]) continue;
            int su=0; for(auto s: sl) su+=ev.used[B[s.first].slotBase+s.second];
            if(su==0||su==k) continue;
            for(auto s: sl){ size_t id=B[s.first].slotBase+s.second; int g=k*ev.used[id]-su; if(g){ gs.push_back({id,g}); gg+=(i128)g*g; } }
        }
        if(gg==0) break;
        i64 step=(i64)((target-ev.LB)/gg); if(step<1) step=1;
        for(auto& g: gs) lam[g.first]+=step*g.second;
    }
    lam=bestLam;
    return bestLB;
}

// ================================================================ compact model
struct CBlock {
    int p=0, E=0, q=0;             // single-prime block; p=0 for a merged list block
    std::vector<int> el;           // compact element ids (all elements of the block)
    std::vector<i64> lam0;         // builder copy of the multipliers
    int tgt0=0; std::vector<int> coef, lvl, lc;     // DP data (single-prime blocks): full coefficient, valuation, level coefficient
    Blk dp; std::vector<int> dpIdx; std::vector<std::pair<int,signed char>> fx; // compiled level DP over the elements that are free at the root
    bool isList=false;
    int nOpt=0; std::vector<int> optStart, optEl;    // list form (CSR over local positions)
    std::vector<u64> elMask;       // [k*words+w]: options containing local element k
    int aliveBase=0, words=0, slotBase=0;
};
static std::vector<CBlock> C;
static int F=0, NS=0, AW=0;
static std::vector<int> felem, fid;
static std::vector<std::vector<std::pair<int,int>>> eslots;   // e -> (block, local k)
static i64 budget=0;
static std::vector<int> rootInE;       // elements fixed into E by phase A

struct Node {
    std::vector<signed char> fix;  // per compact element: +1 in E, -1 not in E, 0 free
    std::vector<u64> alive;        // alive options of the list blocks
    std::vector<i64> lam;          // per compact slot
    int depth=0;
    double weight=1.0;             // fraction of the search tree below this node (for progress only)
};
struct TS {                         // per-thread scratch
    Scratch sc; std::vector<i64> pin, pout, val, ocost; std::vector<char> used; std::vector<int> cnt, q, stamp, touched; int stampVal=0; std::vector<i64> bmax;
    std::vector<std::pair<int,int>> gs; std::vector<i64> bestLam; std::vector<char> bestUsed;
    std::vector<i64> tl, tpi, tpo; std::vector<char> tu;
    void init(){ pin.assign(NS,0); pout.assign(NS,0); used.assign(NS,0); val.assign(C.size(),0); stamp.assign(F+1,-1); bmax.assign(C.size(),0); }
};

static inline bool setFix(Node& nd,int e,int v,std::vector<int>& q){ if(nd.fix[e]==v) return true; if(nd.fix[e]==-v) return false; nd.fix[e]=(signed char)v; q.push_back(e); return true; }

// after options of list block ci were killed: elements in no alive option are out, in all alive options are in
static bool refreshBlock(Node& nd,int ci,TS& ts){
    CBlock& c=C[ci]; const u64* al=&nd.alive[c.aliveBase]; int m=c.el.size();
    ts.cnt.assign(m,0); int na=0;
    for(int w=0;w<c.words;++w){ u64 bits=al[w]; while(bits){ int o=w*64+__builtin_ctzll(bits); bits&=bits-1; ++na; for(int t=c.optStart[o];t<c.optStart[o+1];++t) ts.cnt[c.optEl[t]]++; } }
    if(na==0) return false;
    for(int k=0;k<m;++k){ int e=c.el[k]; if(nd.fix[e]) continue; if(ts.cnt[k]==0){ if(!setFix(nd,e,-1,ts.q)) return false; } else if(ts.cnt[k]==na){ if(!setFix(nd,e,1,ts.q)) return false; } }
    return true;
}
// propagate the element fixings queued in ts.q through the list blocks
static bool propagate(Node& nd,TS& ts){
    while(!ts.q.empty()){
        int e=ts.q.back(); ts.q.pop_back(); int v=nd.fix[e];
        for(auto& s: eslots[e]){
            CBlock& c=C[s.first]; if(!c.isList) continue;
            u64* al=&nd.alive[c.aliveBase]; const u64* mk=&c.elMask[(size_t)s.second*c.words];
            bool ch=false;
            for(int w=0;w<c.words;++w){ u64 old=al[w]; u64 nw= v>0? (old&mk[w]) : (old&~mk[w]); if(nw!=old){ ch=true; al[w]=nw; } }
            if(ch){ if(!refreshBlock(nd,s.first,ts)) return false; }
            else { bool any=false; for(int w=0;w<c.words;++w) any|=(al[w]!=0); if(!any) return false; }
        }
    }
    return true;
}

// block minimum at the node; used: optimal set; pin/pout: minimum with element forced in / out
static i64 evalBlock(int ci,const Node& nd,char* used,i64* pin,i64* pout,TS& ts){
    const CBlock& c=C[ci]; const i64* lam=&nd.lam[c.slotBase];
    if(!c.isList){
        int md=c.dpIdx.size(); ts.tl.resize(md+1); ts.tu.resize(md+1); if(pin){ ts.tpi.resize(md+1); ts.tpo.resize(md+1); }
        for(int j=0;j<md;++j) ts.tl[j]=lam[c.dpIdx[j]];
        i64 v=blockDP(c.dp,ts.tl.data(),nd.fix.data(),used? ts.tu.data():nullptr,pin? ts.tpi.data():nullptr,pin? ts.tpo.data():nullptr,ts.sc);
        if(used){ for(int j=0;j<md;++j) used[c.dpIdx[j]]=ts.tu[j]; for(auto& f: c.fx) used[f.first]=(f.second==1); }
        if(pin){ for(int j=0;j<md;++j){ pin[c.dpIdx[j]]=ts.tpi[j]; pout[c.dpIdx[j]]=ts.tpo[j]; }
            // elements fixed at the root are compiled out of the DP: forcing them the way they are fixed costs nothing extra
            for(auto& f: c.fx){ if(f.second==1){ pin[f.first]=v; pout[f.first]=INF; } else { pin[f.first]=INF; pout[f.first]=v; } } }
        return v;
    }
    const u64* al=&nd.alive[c.aliveBase]; int m=c.el.size();
    i64 best=INF; int bo=-1;
    if(pin){ for(int k=0;k<m;++k){ pin[k]=INF; pout[k]=INF; } ts.ocost.resize(c.nOpt); }
    for(int w=0;w<c.words;++w){ u64 bits=al[w]; while(bits){ int o=w*64+__builtin_ctzll(bits); bits&=bits-1;
        i64 cost=0; for(int t=c.optStart[o];t<c.optStart[o+1];++t) cost+=lam[c.optEl[t]];
        if(cost<best){ best=cost; bo=o; }
        if(pin){ ts.ocost[o]=cost; for(int t=c.optStart[o];t<c.optStart[o+1];++t){ int k=c.optEl[t]; if(cost<pin[k]) pin[k]=cost; } } } }
    if(bo<0) return INF;
    if(used){ memset(used,0,m); for(int t=c.optStart[bo];t<c.optStart[bo+1];++t) used[c.optEl[t]]=1; }
    if(pout){
        // elements outside the best option: pout = best.  Elements of the best option: minimum over the
        // alive options that do not contain them (one scan with stamps).
        std::vector<int>& st=ts.stamp; int nb=c.optStart[bo+1]-c.optStart[bo]; const int* be=&c.optEl[c.optStart[bo]];
        int sv=++ts.stampVal; for(int j=0;j<nb;++j) st[be[j]]=sv;
        for(int k=0;k<m;++k) if(st[k]!=sv) pout[k]=best;
        for(int w=0;w<c.words;++w){ u64 bits=al[w]; while(bits){ int o=w*64+__builtin_ctzll(bits); bits&=bits-1; if(o==bo) continue;
            i64 cost=ts.ocost[o]; int so=++ts.stampVal;
            for(int t=c.optStart[o];t<c.optStart[o+1];++t) st[c.optEl[t]]=so;
            for(int j=0;j<nb;++j){ int k=be[j]; if(st[k]!=so && cost<pout[k]) pout[k]=cost; } } }
    }
    return best;
}
struct Ev { i64 LB; bool infeasible; };
static Ev evalNode(const Node& nd,TS& ts,bool marg){
    i64 LB=0;
    for(size_t ci=0;ci<C.size();++ci){
        int sb=C[ci].slotBase;
        i64 v=evalBlock((int)ci,nd,&ts.used[sb], marg? &ts.pin[sb]:nullptr, marg? &ts.pout[sb]:nullptr, ts);
        ts.val[ci]=v; if(v>=INF) return {INF,true};
        LB+=v;
    }
    return {LB,false};
}
// disagreement of the block optima at the current evaluation; fills ts.gs with the subgradient
static bool subgrad(const Node& nd,TS& ts,i128& gg){
    ts.gs.clear(); gg=0; bool cons=true;
    for(int e=0;e<F;++e){
        if(nd.fix[e]) continue; auto& sl=eslots[e]; int k=sl.size(); if(k<2) continue;
        int su=0; for(auto& s: sl) su+=ts.used[C[s.first].slotBase+s.second];
        if(su==0||su==k) continue;
        cons=false;
        for(auto& s: sl){ int id=C[s.first].slotBase+s.second; int g=k*ts.used[id]-su; if(g){ ts.gs.push_back({id,g}); gg+=(i128)g*g; } }
    }
    return cons;
}
enum { ST_OPEN=0, ST_CLOSED=1, ST_SOLUTION=2 };
static std::atomic<u64> passes(0);
// subgradient ascent from nd.lam; leaves the best multipliers in nd.lam.  ST_SOLUTION: ts.used holds a consistent optimum.
static int optimizeNode(Node& nd,int iters,TS& ts,i64& bestLB){
    bestLB=-INF; ts.bestLam=nd.lam; i64 delta=0; int noImp=0;
    for(int it=0; it<iters; ++it){
        Ev ev=evalNode(nd,ts,false); ++passes;
        if(ev.infeasible){ bestLB=INF; return ST_CLOSED; }
        i128 gg; bool cons=subgrad(nd,ts,gg);
        if(ev.LB>bestLB){ bestLB=ev.LB; ts.bestLam=nd.lam; noImp=0; } else ++noImp;
        if(ev.LB>budget){ return ST_CLOSED; }
        if(cons){ return ST_SOLUTION; }
        if(delta==0){ delta=(budget-ev.LB)/2+1; }
        if(noImp>0 && noImp%STALL==0){ delta=delta/2+1; if(delta<1024) break; }
        if(gg==0) break;
        i128 target=(i128)bestLB+delta;
        i64 step=(i64)((target-ev.LB)/gg); if(step<1) step=1;
        for(auto& g: ts.gs) nd.lam[g.first]+=step*g.second;
    }
    nd.lam=ts.bestLam;
    return ST_OPEN;
}
// marginals at nd.lam -> reduced-cost fixing of elements, regret filtering of options, propagation.
// returns ST_CLOSED, ST_SOLUTION (ts.used consistent), or ST_OPEN with changed flag
static int filterNode(Node& nd,TS& ts,i64& LB,bool& changed){
    changed=false;
    Ev ev=evalNode(nd,ts,true); ++passes;
    if(ev.infeasible || ev.LB>budget) return ST_CLOSED;
    LB=ev.LB; i64 G=budget-LB;
    { i128 gg; if(subgrad(nd,ts,gg)) return ST_SOLUTION; }
    ts.q.clear();
    for(int e=0;e<F;++e){
        if(nd.fix[e]) continue;
        i128 rin=0, rout=0; bool infIn=false, infOut=false;
        for(auto& s: eslots[e]){ int sid=C[s.first].slotBase+s.second; i64 opt=ts.val[s.first];
            if(ts.pin[sid]>=INF) infIn=true; else rin+=ts.pin[sid]-opt;
            if(ts.pout[sid]>=INF) infOut=true; else rout+=ts.pout[sid]-opt; }
        bool cutIn=infIn||rin>G, cutOut=infOut||rout>G;
        if(cutIn && cutOut) return ST_CLOSED;
        if(cutIn){ nd.fix[e]=-1; ts.q.push_back(e); changed=true; } else if(cutOut){ nd.fix[e]=1; ts.q.push_back(e); changed=true; }
    }
    // option filtering: block regret of the option + for every other block the largest regret of
    // forcing one of the option's elements in (each other block's minimum given the option is at
    // least its minimum given any single forced element)
    for(size_t ci=0;ci<C.size();++ci){
        CBlock& c=C[ci]; if(!c.isList) continue;
        u64* al=&nd.alive[c.aliveBase]; const i64* lam=&nd.lam[c.slotBase]; bool killed=false;
        for(int w=0;w<c.words;++w){ u64 bits=al[w]; while(bits){ int o=w*64+__builtin_ctzll(bits); bits&=bits-1;
            i128 reg=-(i128)ts.val[ci]; ts.touched.clear(); bool dead=false;
            for(int t=c.optStart[o];t<c.optStart[o+1] && !dead;++t){ int k=c.optEl[t]; reg+=lam[k]; int e=c.el[k];
                if(nd.fix[e]==-1){ dead=true; break; }
                for(auto& s: eslots[e]){ if(s.first==(int)ci) continue; int sid=C[s.first].slotBase+s.second;
                    if(ts.pin[sid]>=INF){ dead=true; break; }
                    i64 r=ts.pin[sid]-ts.val[s.first];
                    bool seen=false; for(int b2: ts.touched) if(b2==s.first){ seen=true; break; }
                    if(!seen){ ts.touched.push_back(s.first); ts.bmax[s.first]=r; } else if(r>ts.bmax[s.first]) ts.bmax[s.first]=r; } }
            if(!dead){ for(int b2: ts.touched) reg+=ts.bmax[b2]; if(reg>G) dead=true; }
            if(dead){ al[w]&=~(1ULL<<(o&63)); killed=true; } } }
        if(killed){ changed=true; if(!refreshBlock(nd,(int)ci,ts)) return ST_CLOSED; }
    }
    if(!propagate(nd,ts)) return ST_CLOSED;
    return ST_OPEN;
}

// ================================================================ model construction
static u64 modelHash=1469598103934665603ULL;
static void hashMix(u64 v){ modelHash^=v; modelHash*=1099511628211ULL; }
static std::vector<signed char> rootFix;   // per compact element: fixings established at the root
static i64 budgetBase=0;                   // Dhi - sum of lo[x] over the elements fixed into E by phase A

static void buildCompact(const std::vector<i64>& lamFull,const std::vector<signed char>& fixA,bool& infeasible){
    infeasible=false;
    fid.assign(K+1,-1); felem.clear(); rootInE.clear(); budgetBase=Dhi;
    for(int x=2;x<=K;++x){ if(!adm[x]||slots[x].empty()) continue; if(fixA[x]==0){ fid[x]=felem.size(); felem.push_back(x); } else if(fixA[x]==1){ rootInE.push_back(x); budgetBase-=costLo[x]; } }
    F=felem.size(); C.clear();
    for(auto& b: B){
        int q=b.pw[b.E]; i64 tgt=b.R; CBlock c; c.p=b.p; c.E=b.E; c.q=q;
        for(int k=0;k<(int)b.xs.size();++k){ int x=b.xs[k]; int cf=(int)((i64)b.c[k]*b.pw[b.E-b.v[k]]%q);
            if(fixA[x]==1) tgt=((tgt-cf)%q+q)%q;
            else if(fixA[x]==0){ c.el.push_back(fid[x]); c.coef.push_back(cf); c.lvl.push_back(b.v[k]); c.lc.push_back(b.c[k]); c.lam0.push_back(lamFull[b.slotBase+k]); } }
        c.tgt0=(int)tgt;
        if(c.el.empty()){ if(tgt!=0) infeasible=true; continue; }
        C.push_back(std::move(c));
    }
    rootFix.assign(F,0);
}
// compile the builder state (C, rootFix) into the arrays used by the node routines
static void finalizeModel(Node& root){
    eslots.assign(F,{}); NS=0; AW=0; budget=budgetBase;
    for(size_t ci=0;ci<C.size();++ci){
        CBlock& c=C[ci]; c.slotBase=NS; NS+=c.el.size(); int m=c.el.size();
        for(int k=0;k<m;++k) eslots[c.el[k]].push_back({(int)ci,k});
        if(c.isList){
            c.words=(c.nOpt+63)/64; c.aliveBase=AW; AW+=c.words; c.elMask.assign((size_t)m*c.words,0);
            for(int o=0;o<c.nOpt;++o) for(int t=c.optStart[o];t<c.optStart[o+1];++t) c.elMask[(size_t)c.optEl[t]*c.words+(o>>6)]|=1ULL<<(o&63);
        } else {
            // level DP over the elements that are free at the root; elements fixed in are folded into the
            // target and their multipliers into the budget
            Blk& d=c.dp; d=Blk(); d.p=c.p; d.E=c.E; d.pw.assign(c.E+1,1); for(int i=1;i<=c.E;++i) d.pw[i]=d.pw[i-1]*c.p;
            i64 tgt=c.tgt0; c.dpIdx.clear(); c.fx.clear(); d.fwdSize=0;
            for(int k=0;k<m;++k){ int e=c.el[k]; if(rootFix[e]) c.fx.push_back({k,rootFix[e]});
                if(rootFix[e]==1){ tgt=((tgt-c.coef[k])%c.q+c.q)%c.q; budget-=c.lam0[k]; }
                else if(rootFix[e]==0){ c.dpIdx.push_back(k); d.xs.push_back(e); d.v.push_back(c.lvl[k]); d.c.push_back(c.lc[k]); d.fwdSize+=d.pw[c.lvl[k]]; } }
            d.R=(int)tgt; d.Rdig.assign(c.E,0); { int r=d.R; for(int i=0;i<c.E;++i){ d.Rdig[i]=r%c.p; r/=c.p; } }
            d.slotBase=c.slotBase;
        }
    }
    root.fix=rootFix; root.lam.assign(NS,0); root.alive.assign(AW,0); root.depth=0; root.weight=1.0;
    for(auto& c: C){ for(size_t k=0;k<c.el.size();++k) root.lam[c.slotBase+k]=c.lam0[k];
        if(c.isList) for(int o=0;o<c.nOpt;++o) root.alive[c.aliveBase+(o>>6)]|=1ULL<<(o&63); }
}
static void setOptions(CBlock& c,const std::vector<std::vector<int>>& opts){
    c.isList=true; c.nOpt=opts.size(); c.optStart.assign(1,0); c.optEl.clear();
    for(auto& o: opts){ for(int k: o) c.optEl.push_back(k); c.optStart.push_back(c.optEl.size()); }
}
static std::vector<std::vector<int>> getOptions(const CBlock& c){
    std::vector<std::vector<int>> r(c.nOpt); for(int o=0;o<c.nOpt;++o) r[o].assign(c.optEl.begin()+c.optStart[o],c.optEl.begin()+c.optStart[o+1]); return r;
}
// enumerate all options of the single-prime block c (subsets of its elements that are not fixed out,
// containing every element fixed in, with the right residue) whose cost is <= block optimum + G.
// false if there are more than cap.
static bool enumerateOptions(const CBlock& c,i64 G,size_t cap,std::vector<std::vector<int>>& opts){
    int q=c.q; const i64* lam=c.lam0.data();
    std::vector<int> fr, forced; i64 tgt=c.tgt0;
    for(int k=0;k<(int)c.el.size();++k){ int e=c.el[k]; if(rootFix[e]==1){ tgt=((tgt-c.coef[k])%q+q)%q; forced.push_back(k); } else if(rootFix[e]==0) fr.push_back(k); }
    int m=fr.size();
    if((double)(m+1)*q>4e7) return false;
    std::vector<i64> suf((size_t)(m+1)*q,INF); suf[(size_t)m*q+0]=0;
    for(int i=m-1;i>=0;--i){ int k=fr[i]; i64 w=lam[k]; int cf=c.coef[k]; const i64* nx=&suf[(size_t)(i+1)*q]; i64* cu=&suf[(size_t)i*q];
        for(int s=0;s<q;++s){ i64 a=nx[s]; int t=s-cf; if(t<0) t+=q; i64 bb=nx[t]; if(bb<INF && bb+w<a) a=bb+w; cu[s]=a; } }
    i64 opt=suf[tgt]; opts.clear(); if(opt>=INF) return true;
    std::vector<int> cur; bool over=false; i64 lim=opt+G;
    struct Rec { const CBlock& c; const std::vector<int>& fr; const std::vector<i64>& suf; const i64* lam; int q, m; i64 lim; size_t cap;
        std::vector<int>& cur; const std::vector<int>& forced; std::vector<std::vector<int>>& opts; bool& over;
        void go(int i,int need,i64 cost){
            if(over) return;
            i64 rest=suf[(size_t)i*q+need]; if(rest>=INF || cost+rest>lim) return;
            if(i==m){ std::vector<int> o=forced; o.insert(o.end(),cur.begin(),cur.end()); std::sort(o.begin(),o.end()); opts.push_back(o); if(opts.size()>cap) over=true; return; }
            go(i+1,need,cost);
            int k=fr[i]; int nn=need-c.coef[k]; if(nn<0) nn+=q;
            cur.push_back(k); go(i+1,nn,cost+lam[k]); cur.pop_back();
        } } rec{c,fr,suf,lam,q,m,lim,cap,cur,forced,opts,over};
    rec.go(0,(int)tgt,0);
    return !over;
}
// keep one option per class (same non-private elements, exactly equal reciprocal sum of the private ones).
// An element is private to list block ci if no other list block contains it.
static size_t canonicalize(int ci,std::vector<std::vector<int>>& opts,const std::vector<std::vector<int>>& listBlocksOf){
    CBlock& c=C[ci]; int m=c.el.size();
    std::vector<char> priv(m,1);
    for(int k=0;k<m;++k){ for(int b2: listBlocksOf[c.el[k]]) if(b2!=ci) priv[k]=0; }
    unsigned __int128 L=1; const unsigned __int128 LIM=((unsigned __int128)1)<<100;
    for(int k=0;k<m;++k) if(priv[k] && rootFix[c.el[k]]!=-1){ u64 x=felem[c.el[k]]; u64 g=std::__gcd((u64)(L%x),x); L=L/g*x; if(L>LIM) return 0; }
    typedef std::pair<std::vector<int>,std::pair<u64,u64>> Key;
    std::map<Key,int> seen; std::vector<std::vector<int>> out;
    for(auto& o: opts){
        Key key; unsigned __int128 num=0;
        for(int k: o){ if(priv[k]) num+=L/(u64)felem[c.el[k]]; else key.first.push_back(k); }
        key.second={(u64)(num>>64),(u64)num};
        auto it=seen.find(key);
        if(it==seen.end()){ seen[key]=out.size(); out.push_back(o); }
        else if(o.size()<out[it->second].size()) out[it->second]=o;    // prefer the representative with fewer elements
    }
    size_t removed=opts.size()-out.size(); opts.swap(out); return removed;
}
// join of two list blocks: all pairs of options that agree on the shared elements and whose regrets add
// up to at most G.  false if more than cap pairs.
static bool joinBlocks(const CBlock& a,const CBlock& b,i64 G,size_t cap,CBlock& out,bool build){
    std::map<int,int> posA; for(int k=0;k<(int)a.el.size();++k) posA[a.el[k]]=k;
    std::vector<int> mapB(b.el.size(),-1); std::vector<std::pair<int,int>> sh;
    for(int k=0;k<(int)b.el.size();++k){ auto it=posA.find(b.el[k]); if(it!=posA.end()){ sh.push_back({it->second,k}); mapB[k]=it->second; } }
    auto costs=[&](const CBlock& c,std::vector<i64>& cs){ cs.resize(c.nOpt); i64 mn=INF; for(int o=0;o<c.nOpt;++o){ i64 s=0; for(int t=c.optStart[o];t<c.optStart[o+1];++t) s+=c.lam0[c.optEl[t]]; cs[o]=s; if(s<mn) mn=s; } for(auto& v: cs) v-=mn; };
    std::vector<i64> ra, rb; costs(a,ra); costs(b,rb);
    std::vector<char> inA(a.el.size(),0), inB(b.el.size(),0);
    auto keyOf=[&](const CBlock& c,int o,bool isA){ std::string k(sh.size(),'0'); std::vector<char>& in= isA? inA:inB;
        for(int t=c.optStart[o];t<c.optStart[o+1];++t) in[c.optEl[t]]=1;
        for(size_t s=0;s<sh.size();++s) if(in[isA? sh[s].first: sh[s].second]) k[s]='1';
        for(int t=c.optStart[o];t<c.optStart[o+1];++t) in[c.optEl[t]]=0; return k; };
    std::map<std::string,std::vector<int>> grp; for(int o=0;o<b.nOpt;++o) if(rb[o]<=G) grp[keyOf(b,o,false)].push_back(o);
    std::vector<std::pair<int,int>> pairs;
    for(int o=0;o<a.nOpt;++o){ if(ra[o]>G) continue; auto it=grp.find(keyOf(a,o,true)); if(it==grp.end()) continue;
        for(int o2: it->second) if(ra[o]+rb[o2]<=G){ pairs.push_back({o,o2}); if(pairs.size()>cap) return false; } }
    out.nOpt=pairs.size();
    if(!build) return true;
    out.p=0; out.E=0; out.q=0; out.isList=true; out.el=a.el; out.lam0=a.lam0;
    for(int k=0;k<(int)b.el.size();++k){ if(mapB[k]>=0) out.lam0[mapB[k]]+=b.lam0[k]; else { mapB[k]=out.el.size(); out.el.push_back(b.el[k]); out.lam0.push_back(b.lam0[k]); } }
    std::vector<std::vector<int>> opts; opts.reserve(pairs.size());
    for(auto& pr: pairs){ std::vector<int> o(a.optEl.begin()+a.optStart[pr.first],a.optEl.begin()+a.optStart[pr.first+1]);
        for(int t=b.optStart[pr.second];t<b.optStart[pr.second+1];++t){ int k=b.optEl[t]; bool shared=false; for(auto& s: sh) if(s.second==k){ shared=true; break; } if(!shared) o.push_back(mapB[k]); }
        std::sort(o.begin(),o.end()); opts.push_back(std::move(o)); }
    setOptions(out,opts);
    return true;
}

// ================================================================ search
static std::mutex poolMu, outMu; static std::condition_variable poolCv;
static std::vector<Node> pool; static int busy=0;
static std::atomic<bool> stopAll(false), timeUp(false), found(false);
static std::atomic<u64> nodes(0), closedBound(0), branched(0);
static std::atomic<int> maxDepth(0);
static double doneWeight=0; static std::mutex wMu;
static std::vector<int> foundS;
static double T0wall;
static double wallNow(){ struct timeval tv; gettimeofday(&tv,0); return tv.tv_sec+tv.tv_usec*1e-6; }
static int BRANCHRULE=0;

static void recordSolution(const Node& nd,TS& ts){
    std::vector<char> inE(K+1,0);
    for(int x: rootInE) inE[x]=1;
    for(int e=0;e<F;++e){ bool in=false; if(nd.fix[e]==1) in=true; else if(nd.fix[e]==0){ auto& s=eslots[e][0]; in=ts.used[C[s.first].slotBase+s.second]; } if(in) inE[felem[e]]=1; }
    std::vector<int> S; for(int x=1;x<=K;++x) if(adm[x] && !inE[x]) S.push_back(x);
    std::string why; bool ok=exactCheck(S,why);
    std::lock_guard<std::mutex> lk(outMu);
    if(ok){ if(foundS.empty()) foundS=S; found=true; stopAll=true; }
    else fprintf(stderr,"internal: consistent set failed the exact check (%s)\n",why.c_str());
}
static void addDone(double w){ std::lock_guard<std::mutex> lk(wMu); doneWeight+=w; }

// process one node; children appended to out
static void processNode(Node& nd,TS& ts,std::vector<Node>& out){
    ++nodes; { int d=maxDepth.load(); while(nd.depth>d && !maxDepth.compare_exchange_weak(d,nd.depth)){} }
    i64 LB=0; int st; bool changed=false;
    for(int round=0;;++round){
        st=optimizeNode(nd, round==0? (nd.depth==0? ROOTIT: NODEIT) : REIT, ts, LB);
        if(st==ST_CLOSED){ ++closedBound; addDone(nd.weight); return; }
        if(st==ST_SOLUTION){ recordSolution(nd,ts); if(found) return; }
        st=filterNode(nd,ts,LB,changed);
        if(st==ST_CLOSED){ ++closedBound; addDone(nd.weight); return; }
        if(st==ST_SOLUTION){ recordSolution(nd,ts); if(found) return; }
        if(!changed || round+1>=MAXROUNDS) break;
    }
    if(changed){ // marginals are stale after the last filtering: recompute for the branching decision
        Ev ev=evalNode(nd,ts,true); ++passes; if(ev.infeasible||ev.LB>budget){ ++closedBound; addDone(nd.weight); return; }
        LB=ev.LB; i128 gg; if(subgrad(nd,ts,gg)){ recordSolution(nd,ts); if(found) return; }
    }
    // branching element
    int bestE=-1; i128 bestA=-1, bestB=-1; bool inFirst=true;
    for(int e=0;e<F;++e){
        if(nd.fix[e]) continue; auto& sl=eslots[e];
        int su=0; i128 rin=0, rout=0;
        for(auto& s: sl){ int sid=C[s.first].slotBase+s.second; su+=ts.used[sid]; rin+=ts.pin[sid]-ts.val[s.first]; rout+=ts.pout[sid]-ts.val[s.first]; }
        bool dis=(su!=0 && su!=(int)sl.size());
        i128 a= rin<rout? rin:rout, b= rin<rout? rout:rin;
        if(BRANCHRULE==0){ if(!dis) continue; }
        else if(BRANCHRULE==1){ if(dis) a+=((i128)1<<100); }
        if(a>bestA || (a==bestA && b>bestB)){ bestA=a; bestB=b; bestE=e; inFirst=(rin<=rout); }
    }
    if(bestE<0){ for(int e=0;e<F && bestE<0;++e) if(!nd.fix[e]) bestE=e; }
    if(bestE<0){ // everything fixed: the evaluation above was consistent or infeasible; nothing left
        addDone(nd.weight); ++closedBound; return; }
    ++branched;
    Node a=nd, b=nd; a.depth=b.depth=nd.depth+1; a.weight=b.weight=nd.weight/2;
    int first= inFirst? 1:-1;
    bool okA=true, okB=true;
    ts.q.clear(); a.fix[bestE]=(signed char)first; ts.q.push_back(bestE); okA=propagate(a,ts);
    ts.q.clear(); b.fix[bestE]=(signed char)(-first); ts.q.push_back(bestE); okB=propagate(b,ts);
    if(okB) out.push_back(std::move(b)); else { addDone(nd.weight/2); }
    if(okA) out.push_back(std::move(a)); else { addDone(nd.weight/2); }     // a is processed first
}

static void worker(int tid){
    TS ts; ts.init();
    std::vector<Node> local;
    for(;;){
        if(local.empty()){
            std::unique_lock<std::mutex> lk(poolMu);
            poolCv.wait(lk,[]{ return stopAll.load() || !pool.empty() || busy==0; });
            if(stopAll || (pool.empty() && busy==0)){ poolCv.notify_all(); return; }
            local.push_back(std::move(pool.back())); pool.pop_back(); ++busy;
        }
        Node nd=std::move(local.back()); local.pop_back();
        std::vector<Node> ch; processNode(nd,ts,ch);
        for(auto& c: ch) local.push_back(std::move(c));
        if(wallNow()-T0wall>TLIMIT){ timeUp=true; stopAll=true; }
        if(local.size()>1){
            std::lock_guard<std::mutex> lk(poolMu);
            if(pool.size()<(size_t)THREADS){ pool.push_back(std::move(local.front())); local.erase(local.begin()); poolCv.notify_one(); }
        }
        if(local.empty() || stopAll){
            std::lock_guard<std::mutex> lk(poolMu);
            for(auto& n: local) pool.push_back(std::move(n));
            local.clear(); --busy; poolCv.notify_all();
            if(stopAll) return;
        }
    }
}

// ================================================================ checkpoint
static bool loadCkpt(const std::string& fn,std::vector<Node>& open,const Node& root,u64& nodes0,u64& closed0,u64& branched0,double& done0,double& cpu0,double& wall0){
    FILE* f=fopen(fn.c_str(),"rb"); if(!f) return false;
    u64 hdr[8]; if(fread(hdr,8,8,f)!=8){ fclose(f); return false; }
    if(hdr[0]!=0x45464350ULL || hdr[1]!=(u64)K || hdr[2]!=(u64)F || hdr[3]!=modelHash){ fprintf(stderr,"checkpoint %s does not match this model (K/F/hash) -- refusing to continue\n",fn.c_str()); exit(3); }
    u64 cnt=hdr[4]; nodes0=hdr[5]; closed0=hdr[6]; branched0=hdr[7];
    double dd[3]; if(fread(dd,8,3,f)!=3) exit(3); done0=dd[0]; cpu0=dd[1]; wall0=dd[2];
    TS ts; ts.init();
    for(u64 i=0;i<cnt;++i){
        Node nd=root; int depth; double w; if(fread(&depth,4,1,f)!=1 || fread(&w,8,1,f)!=1) exit(3);
        std::vector<signed char> fx(F); if(fread(fx.data(),1,F,f)!=(size_t)F) exit(3);
        nd.depth=depth; nd.weight=w; ts.q.clear();
        bool ok=true;
        for(int e=0;e<F;++e) if(fx[e] && nd.fix[e]!=fx[e]){ if(nd.fix[e]==-fx[e]){ ok=false; break; } nd.fix[e]=fx[e]; ts.q.push_back(e); }
        if(ok) ok=propagate(nd,ts);
        if(ok) open.push_back(std::move(nd)); else done0+=w;
    }
    fclose(f); return true;
}
static void saveCkpt(const std::string& fn,const std::vector<Node>& open,double cpu,double wall){
    std::string tmp=fn+".tmp"; FILE* f=fopen(tmp.c_str(),"wb");
    u64 hdr[8]={0x45464350ULL,(u64)K,(u64)F,modelHash,(u64)open.size(),nodes.load(),closedBound.load(),branched.load()};
    fwrite(hdr,8,8,f); double dd[3]={doneWeight,cpu,wall}; fwrite(dd,8,3,f);
    for(auto& nd: open){ fwrite(&nd.depth,4,1,f); fwrite(&nd.weight,8,1,f); fwrite(nd.fix.data(),1,F,f); }
    fclose(f); rename(tmp.c_str(),fn.c_str());
}
static void wv(FILE* f,const std::vector<int>& v){ u64 n=v.size(); fwrite(&n,8,1,f); if(n) fwrite(v.data(),4,n,f); }
static void wv(FILE* f,const std::vector<i64>& v){ u64 n=v.size(); fwrite(&n,8,1,f); if(n) fwrite(v.data(),8,n,f); }
static bool rv(FILE* f,std::vector<int>& v){ u64 n; if(fread(&n,8,1,f)!=1) return false; v.resize(n); return n==0 || fread(v.data(),4,n,f)==n; }
static bool rv(FILE* f,std::vector<i64>& v){ u64 n; if(fread(&n,8,1,f)!=1) return false; v.resize(n); return n==0 || fread(v.data(),8,n,f)==n; }
// the root model is saved once and re-loaded by later calls, so that every call works on identical lists
static void saveModel(const std::string& fn){
    std::string tmp=fn+".tmp"; FILE* f=fopen(tmp.c_str(),"wb");
    u64 h[6]={0x45464D4FULL,(u64)K,(u64)needK,(u64)F,(u64)C.size(),(u64)budgetBase}; fwrite(h,8,6,f);
    wv(f,felem); wv(f,rootInE); fwrite(rootFix.data(),1,F,f);
    for(auto& c: C){ int hd[5]={c.p,c.E,c.q,c.tgt0,(int)c.isList}; fwrite(hd,4,5,f); wv(f,c.el); wv(f,c.lam0); wv(f,c.coef); wv(f,c.lvl); wv(f,c.lc); wv(f,c.optStart); wv(f,c.optEl); }
    fclose(f); rename(tmp.c_str(),fn.c_str());
}
static bool loadModel(const std::string& fn){
    FILE* f=fopen(fn.c_str(),"rb"); if(!f) return false;
    u64 h[6]; if(fread(h,8,6,f)!=6 || h[0]!=0x45464D4FULL || h[1]!=(u64)K || h[2]!=(u64)needK){ fprintf(stderr,"model file %s does not match -- refusing\n",fn.c_str()); exit(3); }
    F=(int)h[3]; C.assign(h[4],CBlock()); budgetBase=(i64)h[5];
    bool ok=rv(f,felem) && rv(f,rootInE); rootFix.resize(F); ok=ok && fread(rootFix.data(),1,F,f)==(size_t)F;
    for(auto& c: C){ int hd[5]; ok=ok && fread(hd,4,5,f)==5; c.p=hd[0]; c.E=hd[1]; c.q=hd[2]; c.tgt0=hd[3]; c.isList=hd[4];
        ok=ok && rv(f,c.el) && rv(f,c.lam0) && rv(f,c.coef) && rv(f,c.lvl) && rv(f,c.lc) && rv(f,c.optStart) && rv(f,c.optEl); c.nOpt= c.isList? (int)c.optStart.size()-1 : 0; }
    fclose(f); if(!ok){ fprintf(stderr,"model file %s is truncated -- refusing\n",fn.c_str()); exit(3); }
    fid.assign(K+1,-1); for(int e=0;e<F;++e) fid[felem[e]]=e;
    return true;
}
static double cpuNow(){ struct rusage ru; getrusage(RUSAGE_SELF,&ru); return ru.ru_utime.tv_sec+ru.ru_utime.tv_usec*1e-6+ru.ru_stime.tv_sec+ru.ru_stime.tv_usec*1e-6; }

int main(int argc,char** argv){
    if(argc<4){ fprintf(stderr,"usage: ef witness|prove TARGET K [out=PREFIX] [threads=T] [tlimit=SEC] [listcap=N] [nodeiters=N] [reiters=N] [rounds=N] [branch=R] [nocanon=1] [nolist=1] [quiet=1]\n"); return 1; }
    std::string mode=argv[1]; std::string tstr=argv[2]; int K_=atoi(argv[3]);
    i64 ta, tb=1; { size_t sl=tstr.find('/'); ta=atoll(tstr.substr(0,sl).c_str()); if(sl!=std::string::npos) tb=atoll(tstr.substr(sl+1).c_str()); }
    for(int i=4;i<argc;++i){ std::string a=argv[i];
        if(a.rfind("threads=",0)==0) THREADS=atoi(a.c_str()+8);
        else if(a.rfind("tlimit=",0)==0) TLIMIT=atof(a.c_str()+7);
        else if(a.rfind("out=",0)==0) PREFIX=a.substr(4);
        else if(a.rfind("listcap=",0)==0) LISTCAP=strtoull(a.c_str()+8,0,10);
        else if(a.rfind("rootiters=",0)==0) ROOTIT=atoi(a.c_str()+10);
        else if(a.rfind("nodeiters=",0)==0) NODEIT=atoi(a.c_str()+10);
        else if(a.rfind("reiters=",0)==0) REIT=atoi(a.c_str()+8);
        else if(a.rfind("rounds=",0)==0) MAXROUNDS=atoi(a.c_str()+7);
        else if(a.rfind("stall=",0)==0) STALL=atoi(a.c_str()+6);
        else if(a.rfind("branch=",0)==0) BRANCHRULE=atoi(a.c_str()+7);
        else if(a.rfind("nocanon=",0)==0) NOCANON=atoi(a.c_str()+8);
        else if(a.rfind("nolist=",0)==0) NOLIST=atoi(a.c_str()+7);
        else if(a.rfind("nojoin=",0)==0) NOJOIN=atoi(a.c_str()+7);
        else if(a.rfind("diag=",0)==0) DIAG=atoi(a.c_str()+5);
        else if(a.rfind("rootrounds=",0)==0) ROOTROUNDS=atoi(a.c_str()+11);
        else if(a.rfind("joinfactor=",0)==0) JOINFACTOR=atof(a.c_str()+11);
        else if(a.rfind("joincap=",0)==0) JOINCAP=strtoull(a.c_str()+8,0,10);
        else if(a.rfind("quiet=",0)==0) VERBOSE=!atoi(a.c_str()+6);
        else { fprintf(stderr,"unknown option %s\n",a.c_str()); return 1; } }
    needK=(mode=="witness"); T0wall=wallNow();
    char tag[128]; snprintf(tag,sizeof tag,"target=%s K=%d mode=%s",tstr.c_str(),K_,mode.c_str());
    int rc=setupProblem(ta,tb,K_);
    if(rc==1){ printf("%s NONE (arithmetic: target denominator / residues cannot be met) nodes=0\n",tag); return 0; }
    if(rc==2){ printf("%s NONE (sum of all candidates is below the target) nodes=0\n",tag); return 0; }
    if(needK && !adm[K]){ printf("%s NONE (%d is not a candidate: it cannot occur in any set with this sum) nodes=0\n",tag,K); return 0; }
    if(Dhi>=ONE-2*(i64)K){ printf("%s UNSUPPORTED (Delta >= 1)\n",tag); return 2; }
    int nU=0; for(int x=1;x<=K;++x) nU+=adm[x];
    // ---------------- root model: phase A, compact model, option lists, joins
    Node root; std::string fnM=PREFIX+".model"; bool haveM=false;
    if(!PREFIX.empty()) haveM=loadModel(fnM);
    if(!haveM){
        // ---- phase A
        scrA.resize(THREADS); orderA.resize(B.size()); for(size_t i=0;i<B.size();++i) orderA[i]=i;
        std::sort(orderA.begin(),orderA.end(),[&](int a,int b){ return B[a].fwdSize>B[b].fwdSize; });
        std::vector<signed char> fixRoot(K+1,0); if(needK) fixRoot[K]=-1;
        std::vector<i64> lamFull(NSLOT,0); i64 LBA=0;
        if(VERBOSE) fprintf(stderr,"%s |U|=%d blocks=%zu slots=%zu Dhi=%lld (%.3f/K)\n",tag,nU,B.size(),NSLOT,(long long)Dhi,(double)Dhi/ONE*K);
        for(int x=2;x<=K;++x) if(adm[x]){ i64 bb=costLo[x]; int k=slots[x].size(); for(int t=0;t<k;++t){ auto s=slots[x][t]; lamFull[B[s.first].slotBase+s.second]=bb/k+(t==0?bb%k:0); } }
        EvalA ev; bool cons=false; std::vector<i64> pin(NSLOT), pout(NSLOT);
        bool closed=false;
        for(int rep=0; rep<3 && !closed; ++rep){
            LBA=optimizeA(lamFull,fixRoot,rep==0?ROOTIT:ROOTIT/3,ev,cons);
            if(ev.infeasible || LBA>Dhi){ closed=true; break; }
            int total=0;
            for(int round=0; round<50; ++round){
                evalAllA(lamFull,fixRoot,ev,&pin,&pout);
                if(ev.infeasible || ev.LB>Dhi){ closed=true; break; }
                i64 L2=ev.LB; int changed=0; bool dead=false;
                for(int x=2;x<=K;++x){
                    if(!adm[x] || fixRoot[x]) continue; auto& sl=slots[x]; if(sl.empty()) continue;
                    i128 lin=L2, lout=L2; bool infIn=false, infOut=false;
                    for(auto s: sl){ size_t sid=B[s.first].slotBase+s.second; i64 opt=ev.val[s.first];
                        if(pin[sid]>=INF) infIn=true; else lin+=pin[sid]-opt;
                        if(pout[sid]>=INF) infOut=true; else lout+=pout[sid]-opt; }
                    bool cutIn=infIn||lin>Dhi, cutOut=infOut||lout>Dhi;
                    if(cutIn && cutOut){ dead=true; break; }
                    if(cutIn){ fixRoot[x]=-1; ++changed; } else if(cutOut){ fixRoot[x]=1; ++changed; }
                }
                if(dead){ closed=true; break; }
                total+=changed; if(!changed) break;
            }
            if(VERBOSE) fprintf(stderr,"phase A rep %d: LB-Dhi=%lld newly fixed=%d t=%.1fs\n",rep,(long long)(LBA-Dhi),total,wallNow()-T0wall);
            if(total==0 && rep>0) break;
        }
        if(closed){ printf("%s NONE (closed by the root Lagrangian bound) nodes=1\n",tag); return 0; }
        bool inf0=false; buildCompact(lamFull,fixRoot,inf0);
        if(inf0){ printf("%s NONE (a block without free elements has a non-zero residue) nodes=1\n",tag); return 0; }
        // ---- root tightening rounds
        TS ts; size_t removedCanon=0; i64 LB=LBA;
        for(int round=0; round<ROOTROUNDS; ++round){
            finalizeModel(root); ts.init(); ts.q.clear();
            bool okr=true; for(size_t ci=0;ci<C.size() && okr;++ci) if(C[ci].isList) okr=refreshBlock(root,(int)ci,ts);
            if(okr) okr=propagate(root,ts);
            bool rclosed=!okr;
            for(int r=0;r<8 && !rclosed && !found;++r){
                int st=optimizeNode(root, 300, ts, LB);
                if(st==ST_CLOSED){ rclosed=true; break; }
                if(st==ST_SOLUTION){ recordSolution(root,ts); if(found) break; }
                bool ch; st=filterNode(root,ts,LB,ch);
                if(st==ST_CLOSED){ rclosed=true; break; }
                if(st==ST_SOLUTION){ recordSolution(root,ts); if(found) break; }
                if(!ch) break;
            }
            if(rclosed){ printf("%s NONE (closed during root tightening, round %d) nodes=1 cpu=%.1f wall=%.1f\n",tag,round,cpuNow(),wallNow()-T0wall); return 0; }
            if(found) break;
            int newFix=0; for(int e=0;e<F;++e) if(root.fix[e]!=rootFix[e]) ++newFix;
            rootFix=root.fix;
            for(auto& c: C){ for(size_t k=0;k<c.el.size();++k) c.lam0[k]=root.lam[c.slotBase+k];
                if(c.isList){ std::vector<std::vector<int>> keep; for(int o=0;o<c.nOpt;++o) if(root.alive[c.aliveBase+(o>>6)]>>(o&63)&1) keep.push_back(std::vector<int>(c.optEl.begin()+c.optStart[o],c.optEl.begin()+c.optStart[o+1])); setOptions(c,keep); } }
            i64 G=budget-LB; if(G<0) G=0;
            int nConv=0, nJoin=0; bool dead=false;
            if(!NOLIST){
                // (a) DP blocks whose option list within the gap is small become list blocks
                std::vector<std::vector<std::vector<int>>> allOpts(C.size()); std::vector<char> ok(C.size(),0);
                #pragma omp parallel for schedule(dynamic,1) num_threads(THREADS)
                for(size_t ci=0;ci<C.size();++ci){ if(!C[ci].isList) ok[ci]=enumerateOptions(C[ci],G,LISTCAP,allOpts[ci]); }
                for(size_t ci=0;ci<C.size();++ci) if(ok[ci]){ if(allOpts[ci].empty()) dead=true; else { setOptions(C[ci],allOpts[ci]); ++nConv; } }
                // (b) equal-sum classes
                if(!NOCANON && !dead){
                    std::vector<std::vector<int>> lbo(F); for(size_t ci=0;ci<C.size();++ci) if(C[ci].isList) for(int e: C[ci].el) lbo[e].push_back((int)ci);
                    for(size_t ci=0;ci<C.size();++ci) if(C[ci].isList){ auto o=getOptions(C[ci]); size_t r=canonicalize((int)ci,o,lbo); if(r){ removedCanon+=r; setOptions(C[ci],o); } }
                }
                // (c) joins of list blocks that share elements
                if(!NOJOIN && !dead){
                    std::map<std::pair<int,int>,int> shareCnt;
                    { std::vector<std::vector<int>> lbo(F); for(size_t ci=0;ci<C.size();++ci) if(C[ci].isList) for(int e: C[ci].el) if(rootFix[e]==0) lbo[e].push_back((int)ci);
                      for(int e=0;e<F;++e) for(size_t i=0;i<lbo[e].size();++i) for(size_t j=i+1;j<lbo[e].size();++j) shareCnt[{lbo[e][i],lbo[e][j]}]++; }
                    std::vector<std::pair<std::pair<int,int>,int>> cand(shareCnt.begin(),shareCnt.end());
                    struct JC { double score; int a,b; size_t n; }; std::vector<JC> jc(cand.size());
                    #pragma omp parallel for schedule(dynamic,4) num_threads(THREADS)
                    for(size_t t=0;t<cand.size();++t){ int a=cand[t].first.first, b=cand[t].first.second; CBlock tmp; size_t lim=(size_t)(JOINFACTOR*(C[a].nOpt+C[b].nOpt))+JOINADD; if(lim>JOINCAP) lim=JOINCAP;
                        bool okj=joinBlocks(C[a],C[b],G,lim,tmp,false); jc[t]={ okj? (double)tmp.nOpt/(C[a].nOpt+C[b].nOpt) : 1e300, a,b,(size_t)tmp.nOpt }; }
                    std::sort(jc.begin(),jc.end(),[](const JC& x,const JC& y){ if(x.score!=y.score) return x.score<y.score; if(x.a!=y.a) return x.a<y.a; return x.b<y.b; });
                    std::vector<char> usedB(C.size(),0), removed(C.size(),0);
                    for(auto& j: jc){ if(j.score>=1e299) break; if(usedB[j.a]||usedB[j.b]) continue;
                        if(j.n==0){ dead=true; break; }
                        CBlock m; joinBlocks(C[j.a],C[j.b],G,(size_t)-1,m,true); usedB[j.a]=usedB[j.b]=1; C[j.a]=std::move(m); removed[j.b]=1; ++nJoin; }
                    if(nJoin){ std::vector<CBlock> C2; for(size_t ci=0;ci<C.size();++ci) if(!removed[ci]) C2.push_back(std::move(C[ci])); C.swap(C2); }
                }
            }
            if(dead){ printf("%s NONE (a block has no option within the gap; root tightening round %d) nodes=1 cpu=%.1f wall=%.1f\n",tag,round,cpuNow(),wallNow()-T0wall); return 0; }
            if(VERBOSE){ int nf=0, nl=0; size_t no=0, cost=0; for(int e=0;e<F;++e) if(!rootFix[e]) ++nf; for(auto& c: C) if(c.isList){ ++nl; no+=c.nOpt; cost+=c.optEl.size(); }
                fprintf(stderr,"root round %d: gap=%.4f el  free=%d  blocks=%zu (list %d, options %zu, option cells %zu)  newly fixed=%d converted=%d joined=%d canon-removed=%zu t=%.1fs\n",round,(double)G/((double)ONE/K),nf,C.size(),nl,no,cost,newFix,nConv,nJoin,removedCanon,wallNow()-T0wall); }
            if(nConv==0 && nJoin==0 && newFix==0 && round>0) break;
        }
        if(!found && !PREFIX.empty()) saveModel(fnM);
    }
    if(!found){
        finalizeModel(root); TS ts; ts.init(); ts.q.clear();
        bool okr=true; for(size_t ci=0;ci<C.size() && okr;++ci) if(C[ci].isList) okr=refreshBlock(root,(int)ci,ts);
        if(okr) okr=propagate(root,ts);
        if(!okr){ printf("%s NONE (list propagation at the root) nodes=1\n",tag); return 0; }
        if(DIAG){
            int nf=0; for(int e=0;e<F;++e) if(!root.fix[e]) ++nf;
            fprintf(stderr,"DIAG free=%d\nDIAG DP blocks:",nf);
            for(auto& c: C) if(!c.isList){ int f=0; for(int e: c.el) if(!root.fix[e]) ++f; fprintf(stderr," %d^%d(%d)",c.p,c.E,f); }
            fprintf(stderr,"\nDIAG list blocks (p:alive options/free elements):");
            for(auto& c: C) if(c.isList){ int f=0; for(int e: c.el) if(!root.fix[e]) ++f; int a=0; for(int w=0;w<c.words;++w) a+=__builtin_popcountll(root.alive[c.aliveBase+w]); if(a>1) fprintf(stderr," %d:%d/%d",c.p,a,f); }
            int onlyDP=0, inList=0; std::map<int,int> byMaxP;
            for(int e=0;e<F;++e) if(!root.fix[e]){ bool l=false; for(auto& s: eslots[e]) if(C[s.first].isList) l=true; if(l) ++inList; else ++onlyDP;
                int x=felem[e], mp=1; for(int p: primes){ if(p>x) break; if(x%p==0) mp=p; } byMaxP[mp<=37? 37 : mp<=150? 150 : mp<=556? 556 : 99999]++; }
            fprintf(stderr,"\nDIAG free elements: in a list block %d, only in DP blocks %d; by largest prime factor: <=37: %d, <=150: %d, <=556: %d, larger: %d\n",inList,onlyDP,byMaxP[37],byMaxP[150],byMaxP[556],byMaxP[99999]);
        }
        hashMix(F); for(int e=0;e<F;++e){ hashMix(felem[e]); hashMix((u64)(rootFix[e]+2)); }
        for(auto& c: C){ hashMix(c.el.size()); hashMix(c.isList); if(c.isList){ hashMix(c.nOpt); for(int v: c.optEl) hashMix(v); } }
    }
    // ---------------- search
    std::vector<Node> open; u64 n0=0,c0=0,b0=0; double done0=0,cpu0=0,wall0=0;
    std::string fnC=PREFIX+".ckpt";
    bool resumed=false;
    if(!PREFIX.empty()) resumed=loadCkpt(fnC,open,root,n0,c0,b0,done0,cpu0,wall0);
    if(!resumed) open.push_back(root);
    else if(VERBOSE) fprintf(stderr,"resumed from %s: %zu open nodes, %llu nodes done, done fraction %.6f\n",fnC.c_str(),open.size(),(unsigned long long)n0,done0);
    nodes=n0; closedBound=c0; branched=b0; doneWeight=done0;
    // keep the deepest nodes on top
    std::sort(open.begin(),open.end(),[](const Node& a,const Node& b){ return a.depth<b.depth; });
    pool=std::move(open);
    std::atomic<bool> finished(false);
    std::thread rep([&]{ double last=wallNow(); while(!finished){ std::this_thread::sleep_for(std::chrono::milliseconds(200)); if(!VERBOSE) continue; double t=wallNow(); if(t-last>=20){ last=t; double d; { std::lock_guard<std::mutex> lk(wMu); d=doneWeight; }
        fprintf(stderr,"  [%.0fs] nodes=%llu closed=%llu branched=%llu maxdepth=%d passes=%llu done=%.3e\n",t-T0wall,(unsigned long long)nodes.load(),(unsigned long long)closedBound.load(),(unsigned long long)branched.load(),maxDepth.load(),(unsigned long long)passes.load(),d); } } });
    std::vector<std::thread> th; for(int t=0;t<THREADS;++t) th.emplace_back(worker,t); for(auto& t: th) t.join();
    finished=true; rep.join();
    double cpu=cpuNow()+cpu0, wall=wallNow()-T0wall+wall0;
    if(found){
        printf("%s FOUND |S|=%zu nodes=%llu passes=%llu cpu=%.1f wall=%.1f S=",tag,foundS.size(),(unsigned long long)nodes.load(),(unsigned long long)passes.load(),cpu,wall);
        for(size_t i=0;i<foundS.size();++i) printf(i?",%d":"%d",foundS[i]); printf("\n");
    } else if(timeUp || !pool.empty()){
        if(!PREFIX.empty()) saveCkpt(fnC,pool,cpu,wall);
        printf("%s UNDECIDED open=%zu nodes=%llu closed=%llu branched=%llu maxdepth=%d done=%.6e passes=%llu cpu=%.1f wall=%.1f\n",tag,pool.size(),(unsigned long long)nodes.load(),(unsigned long long)closedBound.load(),(unsigned long long)branched.load(),maxDepth.load(),doneWeight,(unsigned long long)passes.load(),cpu,wall);
    } else {
        printf("%s NONE (all nodes closed) nodes=%llu branched=%llu maxdepth=%d passes=%llu cpu=%.1f wall=%.1f\n",tag,(unsigned long long)nodes.load(),(unsigned long long)branched.load(),maxDepth.load(),(unsigned long long)passes.load(),cpu,wall);
        if(!PREFIX.empty()) remove(fnC.c_str());
    }
    return 0;
}
