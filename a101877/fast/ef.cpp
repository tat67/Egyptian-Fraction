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
#include <random>
#include <omp.h>
#include <cmath>
#include <map>
#include <thread>
#include <mutex>
#include <atomic>
#include <condition_variable>
#include <sys/resource.h>
#include <sys/time.h>
#include <unistd.h>

static int THREADS=4;
static double TLIMIT=1e18;
static std::string PREFIX="";
static bool needK=false;
static int ROOTIT=6000, NODEIT=200, REIT=80, MAXROUNDS=16, STALL=30;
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
// Multiplier bound (needed for the "infinite" sentinel of the DPs): every evaluation uses multipliers with
// sum over each block of |lambda| <= LAMSUM_LIMIT = INF/4.  Then every finite DP value lies in (-INF/4, INF/4) and
// every value derived from an infeasible state stays >= 3/4 INF, so the tests "v >= INF/2" classify correctly
// and no sum overflows.  The subgradient loops maintain the sums and stop (returning to the best multipliers seen,
// which satisfied the bound) as soon as an update would violate it.
static const i64 LAMSUM_LIMIT=INF/4;
static std::vector<int> slotBlkA;
static i64 optimizeA(std::vector<i64>& lam,const std::vector<signed char>& fix,int iters,EvalA& best,bool& cons){
    EvalA ev; i64 bestLB=-INF; std::vector<i64> bestLam=lam; cons=false;
    i64 delta=0; int noImp=0;
    if(slotBlkA.size()!=NSLOT){ slotBlkA.assign(NSLOT,0); for(size_t i=0;i<B.size();++i) for(size_t k=0;k<B[i].xs.size();++k) slotBlkA[B[i].slotBase+k]=(int)i; }
    std::vector<i64> sumAbs(B.size(),0); for(size_t id=0;id<NSLOT;++id){ i64 v=lam[id]; sumAbs[slotBlkA[id]]+= v<0? -v:v; }
    for(i64 v: sumAbs) if(v>LAMSUM_LIMIT){ fprintf(stderr,"INTERNAL ERROR: multiplier bound violated on entry (phase A)\n"); abort(); }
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
        bool over=false;
        for(auto& g: gs){ i64 o=lam[g.first], nw=o+step*g.second; lam[g.first]=nw; i64& sa=sumAbs[slotBlkA[g.first]]; sa+=(nw<0? -nw:nw)-(o<0? -o:o); if(sa>LAMSUM_LIMIT) over=true; }
        if(over) break;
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
    Blk dp; std::vector<int> dpIdx, dpOf; std::vector<std::pair<int,signed char>> fx; // compiled level DP over the elements that are free at the root (dpOf: local k -> DP index or -1)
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
// Prefix cache of one DP block (per thread).  The level DP processes the block's elements level by level
// (valuation descending); inside a level the order is free.  Elements whose multiplier has changed in a recent
// pass ("volatile") are ordered last inside their level, and the forward tables of all positions are kept,
// so a pass in which only volatile multipliers changed restarts at the first volatile position q0 instead
// of position 0.  The result is the same exact block minimum (checked against the full DP with incr=3).
struct DPStep { int kind, k, v, lvl; size_t off; };            // kind 0: one element (DP index k); kind 1: profile of level lvl
struct DPLevel { int v=0, S=0, lastR=-1; std::vector<int> stab; std::vector<i64> prof, ptab; };
struct DPC { std::vector<char> vol; std::vector<DPStep> steps; std::vector<DPLevel> lev; std::vector<i64> fwd; int q0=0, nvol=0; bool valid=false, init=false; };
struct TS {                         // per-thread scratch
    Scratch sc; std::vector<i64> pin, pout, val, ocost; std::vector<char> used; std::vector<int> cnt, q, stamp, touched; int stampVal=0; std::vector<i64> bmax;
    std::vector<std::pair<int,int>> gs; std::vector<i64> bestLam; std::vector<char> bestUsed;
    std::vector<i64> tl, tpi, tpo; std::vector<char> tu;
    std::vector<char> dirty; std::vector<DPC> dpc; bool useInc=false;
    std::vector<double> cdir; std::vector<char> cin; std::vector<int> cel; std::vector<i64> incs, sumAbs; double cnrm=0;
    void init(){ pin.assign(NS,0); pout.assign(NS,0); used.assign(NS,0); val.assign(C.size(),0); stamp.assign(F+1,-1); bmax.assign(C.size(),0); dirty.assign(C.size(),1); dpc.assign(C.size(),DPC()); useInc=false; }
};

// ---------------------------------------------------------------- dominance clauses (see NOTES.md, rule R9)
// literal = 2*e + 1 ("e in E") or 2*e ("e not in E"); a clause is the OR of its literals.
static int NODOM=0;
static std::vector<int> clStart, clLit;
static std::vector<int> occInStart, occIn, occOutStart, occOut;   // clauses to look at when e is fixed in / out
static void buildOcc(){
    size_t nc=clStart.empty()? 0 : clStart.size()-1;
    occInStart.assign(F+1,0); occOutStart.assign(F+1,0);
    for(size_t ci=0;ci<nc;++ci) for(int t=clStart[ci];t<clStart[ci+1];++t){ int l=clLit[t]; if(l&1) occOutStart[(l>>1)+1]++; else occInStart[(l>>1)+1]++; }
    for(int e=0;e<F;++e){ occInStart[e+1]+=occInStart[e]; occOutStart[e+1]+=occOutStart[e]; }
    occIn.assign(occInStart[F],0); occOut.assign(occOutStart[F],0);
    std::vector<int> pi(occInStart.begin(),occInStart.end()-1), po(occOutStart.begin(),occOutStart.end()-1);
    for(size_t ci=0;ci<nc;++ci) for(int t=clStart[ci];t<clStart[ci+1];++t){ int l=clLit[t]; if(l&1) occOut[po[l>>1]++]=(int)ci; else occIn[pi[l>>1]++]=(int)ci; }
}
static inline bool setFix(Node& nd,int e,int v,std::vector<int>& q){ if(nd.fix[e]==v) return true; if(nd.fix[e]==-v) return false; nd.fix[e]=(signed char)v; q.push_back(e); return true; }

// clause ci under the fixings of nd: false = violated; a unit clause fixes its last literal
static inline bool clauseCheck(Node& nd,int ci,std::vector<int>& q){
    int un=-1, nun=0;
    for(int u=clStart[ci];u<clStart[ci+1];++u){ int l=clLit[u]; int f=nd.fix[l>>1]; if(f==((l&1)?1:-1)) return true; if(f==0){ un=l; if(++nun>1) return true; } }
    if(nun==0) return false;
    return setFix(nd,un>>1,(un&1)?1:-1,q);
}
static bool clauseInit(Node& nd,std::vector<int>& q){
    size_t nc=clStart.empty()? 0 : clStart.size()-1;
    for(size_t ci=0;ci<nc;++ci) if(!clauseCheck(nd,(int)ci,q)) return false;
    return true;
}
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
        if(!occInStart.empty()){
            if(v>0){ for(int t=occInStart[e];t<occInStart[e+1];++t) if(!clauseCheck(nd,occIn[t],ts.q)) return false; }
            else   { for(int t=occOutStart[e];t<occOutStart[e+1];++t) if(!clauseCheck(nd,occOut[t],ts.q)) return false; }
        }
    }
    return true;
}

static int INCR=2, D0C=1, STALLC=60, GROW=100;
// level DP of block ci with the prefix cache (same recurrences as blockDP in core.h; only the order inside a
// level and the starting position differ).  used: block-local slots.
static inline void dpElem(const i64* f,i64* cu,int S,int cc,i64 w,int fx){
    if(fx==1){ for(int t=0;t<S;++t){ int u=t+cc; if(u>=S) u-=S; cu[u]= f[t]>=INF? INF : f[t]+w; } }
    else { int n1=S-cc;
        for(int t=0;t<n1;++t){ i64 val=f[t]+w; i64 o=f[t+cc]; cu[t+cc]= val<o? val:o; }
        for(int t=n1;t<S;++t){ i64 val=f[t]+w; i64 o=f[t-n1]; cu[t-n1]= val<o? val:o; } }
}
static i64 dpEval(int ci,const Node& nd,char* used,TS& ts){
    const CBlock& c=C[ci]; const Blk& b=c.dp; const int p=b.p, E=b.E, M=(int)b.xs.size();
    DPC& d=ts.dpc[ci]; const i64* lam=&nd.lam[c.slotBase]; const signed char* fix=nd.fix.data();
    if(!d.init){ d.init=true; d.vol.assign(M,0); d.nvol=0; d.valid=false; }
    std::vector<i64>& cur=ts.sc.cur; std::vector<i64>& tmp=ts.sc.h; int curV, start; const int NST0=(int)d.steps.size();
    if(!d.valid || d.q0>=NST0){
        // rebuild: per level (valuation descending) the stable elements first -- as one profile step when the
        // level's state space is small compared with the number of stable elements -- then the volatile elements
        d.steps.clear(); d.lev.clear(); d.q0=-1; size_t off=0;
        for(int a=0;a<M;){ int e2=a; while(e2<M && b.v[e2]==b.v[a]) ++e2; int v=b.v[a], S=b.pw[v];
            int nst=0; for(int k=a;k<e2;++k) if(!d.vol[k]) ++nst;
            if(nst>=2 && (long long)S*S<=(long long)nst*(S+16)){
                d.lev.emplace_back(); DPLevel& L=d.lev.back(); L.v=v; L.S=S; L.lastR=-1;
                for(int k=a;k<e2;++k) if(!d.vol[k]) L.stab.push_back(k);
                L.ptab.resize((size_t)nst*S); tmp.assign(S,INF); tmp[0]=0; std::vector<i64>& z=ts.sc.g; z.resize(S);
                for(int i=0;i<nst;++i){ int k=L.stab[i]; i64* T=&L.ptab[(size_t)i*S]; memcpy(T,tmp.data(),sizeof(i64)*S);
                    int fx=fix[b.xs[k]]; if(fx==-1) continue; dpElem(T,tmp.data(),S,b.c[k],lam[c.dpIdx[k]],fx); }
                L.prof.assign(S,INF); for(int t=0;t<S;++t) if(tmp[t]<INF/2) L.prof[t]=tmp[t];
                d.steps.push_back({1,-1,v,(int)d.lev.size()-1,off}); off+=S;
            } else { for(int k=a;k<e2;++k) if(!d.vol[k]){ d.steps.push_back({0,k,v,-1,off}); off+=S; } }
            for(int k=a;k<e2;++k) if(d.vol[k]){ if(d.q0<0) d.q0=(int)d.steps.size(); d.steps.push_back({0,k,v,-1,off}); off+=S; }
            a=e2; }
        if(d.q0<0) d.q0=(int)d.steps.size();
        d.fwd.resize(off+1);
        cur.assign(b.pw[E],INF); cur[0]=0; curV=E; start=0; d.valid=true;
        if(used) for(auto& f: c.fx) used[f.first]=(f.second==1);
    } else {
        const DPStep& s0=d.steps[d.q0]; int S=b.pw[s0.v]; const i64* f0=&d.fwd[s0.off];
        cur.assign(f0,f0+S); curV=s0.v; start=d.q0;
    }
    const int NST=(int)d.steps.size();
    for(int si=start;si<NST;++si){
        const DPStep& stp=d.steps[si]; int v=stp.v;
        while(curV>v){ int want=b.Rdig[E-curV]; int nS=b.pw[curV-1]; for(int t=0;t<nS;++t) cur[t]=cur[t*p+want]; cur.resize(nS); --curV; }
        int S=b.pw[v]; i64* f=&d.fwd[stp.off]; memcpy(f,cur.data(),sizeof(i64)*S);
        if(stp.kind==0){ int k=stp.k; int fx=fix[b.xs[k]]; if(fx==-1) continue; dpElem(f,cur.data(),S,b.c[k],lam[c.dpIdx[k]],fx); }
        else { const i64* pr=d.lev[stp.lvl].prof.data(); i64* cu=cur.data();           // min-plus convolution with the level profile
            for(int t=0;t<S;++t){ i64 best=INF;
                for(int r=0;r<S;++r){ i64 pb=pr[r]; if(pb>=INF) continue; int u=t-r; if(u<0) u+=S; i64 fa=f[u]; if(fa>=INF/2) continue; i64 sm=fa+pb; if(sm<best) best=sm; }
                cu[t]=best; } }
    }
    int lastV=curV;
    i64 best; { std::vector<i64>& t=ts.sc.nb; t=cur; int V=curV; while(V>0){ int want=b.Rdig[E-V]; int nS=b.pw[V-1]; for(int q=0;q<nS;++q) t[q]=t[q*p+want]; --V; } best=t[0]; }
    if(best>=INF/2) return INF;
    if(used){
        int sEnd=0; { int mul=1; for(int dg=E-lastV; dg<E; ++dg){ sEnd+=b.Rdig[dg]*mul; mul*=p; } }
        int st=sEnd, V=lastV; i64 val=best;
        for(int si=NST-1;si>=0;--si){
            const DPStep& stp=d.steps[si]; int v=stp.v; while(V<v){ st=st*p+b.Rdig[E-V-1]; ++V; }
            const i64* f=&d.fwd[stp.off]; int S=b.pw[v];
            if(stp.kind==0){ int k=stp.k; int fx=fix[b.xs[k]]; int sl=c.dpIdx[k];
                if(fx==-1 || (fx!=1 && f[st]==val)){ used[sl]=0; continue; }
                used[sl]=1; st-=b.c[k]; if(st<0) st+=S; val-=lam[sl]; }
            else { DPLevel& L=d.lev[stp.lvl]; int rr=-1;
                for(int r=0;r<S;++r){ i64 pb=L.prof[r]; if(pb>=INF) continue; int u=st-r; if(u<0) u+=S; i64 fa=f[u]; if(fa>=INF/2) continue; if(fa+pb==val){ rr=r; break; } }
                if(rr<0){ fprintf(stderr,"INTERNAL ERROR: profile backtracking failed (block %d) level v=%d S=%d st=%d val=%lld start=%d q0=%d si=%d NST=%d best=%lld\n",b.p,v,S,st,(long long)val,start,d.q0,si,NST,(long long)best);
                    for(int r=0;r<S;++r){ int u=st-r; if(u<0) u+=S; fprintf(stderr,"   r=%d prof=%lld f=%lld sum=%lld\n",r,(long long)L.prof[r],(long long)f[u],(long long)(L.prof[r]+f[u])); }
                    for(int q=si+1;q<NST;++q) fprintf(stderr,"   later step %d kind=%d k=%d v=%d fix=%d\n",q,d.steps[q].kind,d.steps[q].k,d.steps[q].v,d.steps[q].kind==0? (int)fix[b.xs[d.steps[q].k]] : 9);
                    abort(); }
                if(rr!=L.lastR){ L.lastR=rr; int s2=rr; i64 v2=L.prof[rr];        // optimal stable subset of this level for residue rr
                    for(int i=(int)L.stab.size()-1;i>=0;--i){ int k=L.stab[i]; int fx=fix[b.xs[k]]; int sl=c.dpIdx[k]; const i64* T=&L.ptab[(size_t)i*S];
                        if(fx==-1 || (fx!=1 && T[s2]==v2)){ used[sl]=0; continue; }
                        used[sl]=1; s2-=b.c[k]; if(s2<0) s2+=S; v2-=lam[sl]; } }
                st-=rr; if(st<0) st+=S; val-=L.prof[rr]; }
        }
    }
    return best;
}
// block minimum at the node; used: optimal set; pin/pout: minimum with element forced in / out
static i64 evalBlock(int ci,const Node& nd,char* used,i64* pin,i64* pout,TS& ts){
    const CBlock& c=C[ci]; const i64* lam=&nd.lam[c.slotBase];
    if(!c.isList && !pin && ts.useInc){
        i64 v=dpEval(ci,nd,used,ts);
        if(INCR==3){   // cross-check against the full DP in canonical order
            int md=c.dpIdx.size(); ts.tl.resize(md+1); for(int j=0;j<md;++j) ts.tl[j]=lam[c.dpIdx[j]];
            i64 v2=blockDP(c.dp,ts.tl.data(),nd.fix.data(),nullptr,nullptr,nullptr,ts.sc);
            i64 su=0; if(v<INF && used){ for(int j=0;j<md;++j) if(used[c.dpIdx[j]]) su+=lam[c.dpIdx[j]]; } else su=v;
            if(v!=v2 || su!=v){ fprintf(stderr,"INTERNAL ERROR: prefix-cached DP disagrees with the full DP (block %d: %lld vs %lld, set cost %lld)\n",c.p,(long long)v,(long long)v2,(long long)su); abort(); }
        }
        return v;
    }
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
// incr: blocks whose multipliers did not change since the previous evaluation of the same node (same fixings,
// same alive options) keep their value and optimal set (ts.val, ts.used); only the blocks flagged in ts.dirty
// are recomputed.  The result is identical to a full evaluation.
static std::vector<int> slotBlock, slotElem;
static int CFM=1; static double CFMG=1.5;
static std::vector<i64> elemCost;     // per compact element: sum of its multipliers over its blocks (invariant; checked with incr=3)
static Ev evalNode(const Node& nd,TS& ts,bool marg,bool incr=false){
    i64 LB=0;
    for(size_t ci=0;ci<C.size();++ci){
        if(incr && !ts.dirty[ci]){ LB+=ts.val[ci]; continue; }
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
    struct IncGuard { TS& t; IncGuard(TS& x,bool on):t(x){ t.useInc=on; } ~IncGuard(){ t.useInc=false; } } incGuard(ts,INCR>=2);
    if(INCR>=2) for(size_t ci=0;ci<C.size();++ci){ if(C[ci].isList) continue; DPC& d=ts.dpc[ci]; d.valid=false;      // fixings / multipliers may have changed
        if(d.init && d.nvol>std::max(24,(int)d.vol.size()/6)){ std::fill(d.vol.begin(),d.vol.end(),0); d.nvol=0; } }
    ts.sumAbs.assign(C.size(),0); for(int id=0;id<NS;++id){ i64 v=nd.lam[id]; ts.sumAbs[slotBlock[id]]+= v<0? -v:v; }
    for(i64 v: ts.sumAbs) if(v>LAMSUM_LIMIT){ fprintf(stderr,"INTERNAL ERROR: multiplier bound violated on entry\n"); abort(); }
    bool over=false;
    for(int it=0; it<iters; ++it){
        Ev ev=evalNode(nd,ts,false,INCR && it>0); ++passes;
        if(INCR) std::fill(ts.dirty.begin(),ts.dirty.end(),0);
        if(ev.infeasible){ bestLB=INF; return ST_CLOSED; }
        i128 gg; bool cons=subgrad(nd,ts,gg);
        if(ev.LB>bestLB){ bestLB=ev.LB; ts.bestLam=nd.lam; noImp=0; } else ++noImp;
        if(ev.LB>budget){ return ST_CLOSED; }
        if(cons){ return ST_SOLUTION; }
        // step-size control (affects only how fast the bound improves, never its validity): target level
        // bestLB+delta; delta starts at gap/D0 (D0 = 2 at the root, D0C in child nodes, whose multipliers are
        // inherited and already near-optimal), is halved after STALL passes without improvement and
        // multiplied by GROW/100 after an improving pass.
        if(delta==0){ delta=(budget-ev.LB)/(nd.depth==0? 2 : D0C)+1; }
        else if(noImp==0 && GROW>100){ delta=(i64)((i128)delta*GROW/100); if(delta>(budget-bestLB)/2+1) delta=(budget-bestLB)/2+1; }
        if(noImp>0 && noImp%(nd.depth==0? STALL : STALLC)==0){ delta=delta/2+1; if(delta<1024) break; }
        if(gg==0) break;
        i128 target=(i128)bestLB+delta;
        if(CFM && nd.depth>0){
            // deflected subgradient (Camerini-Fratta-Maffioli): direction = g + beta * previous direction, beta > 0 only when
            // the two form an obtuse angle.  The increments are rounded per element so that the multipliers of every
            // element still sum to its cost exactly (the validity of the bound only needs that).
            if(ts.cdir.size()!=(size_t)NS){ ts.cdir.assign(NS,0.0); ts.cin.assign(F,0); ts.cel.clear(); ts.cnrm=0; }
            if(it==0){ for(int e: ts.cel){ ts.cin[e]=0; for(auto& sl: eslots[e]) ts.cdir[C[sl.first].slotBase+sl.second]=0; } ts.cel.clear(); ts.cnrm=0; }
            double dot=0; for(auto& g: ts.gs) dot+=g.second*ts.cdir[g.first];
            double beta=(ts.cnrm>0 && dot<0)? -CFMG*dot/ts.cnrm : 0.0;
            if(beta==0.0){ for(int e: ts.cel){ ts.cin[e]=0; for(auto& sl: eslots[e]) ts.cdir[C[sl.first].slotBase+sl.second]=0; } ts.cel.clear(); }
            else for(int e: ts.cel) for(auto& sl: eslots[e]) ts.cdir[C[sl.first].slotBase+sl.second]*=beta;
            for(auto& g: ts.gs){ ts.cdir[g.first]+=g.second; int e=slotElem[g.first]; if(!ts.cin[e]){ ts.cin[e]=1; ts.cel.push_back(e); } }
            double nrm=0, mx=0; for(int e: ts.cel) for(auto& sl: eslots[e]){ double v=ts.cdir[C[sl.first].slotBase+sl.second]; nrm+=v*v; if(v>mx) mx=v; if(-v>mx) mx=-v; }
            if(nrm<0.25*(double)gg){   // the deflected direction has collapsed: restart from the plain subgradient
                for(int e: ts.cel){ ts.cin[e]=0; for(auto& sl: eslots[e]) ts.cdir[C[sl.first].slotBase+sl.second]=0; } ts.cel.clear();
                for(auto& g: ts.gs){ ts.cdir[g.first]=g.second; int e=slotElem[g.first]; if(!ts.cin[e]){ ts.cin[e]=1; ts.cel.push_back(e); } }
                nrm=(double)gg; mx=0; for(auto& g: ts.gs){ double v=g.second<0? -g.second:g.second; if(v>mx) mx=v; } }
            ts.cnrm=nrm; if(nrm<=0) break;
            double stepd=(double)(target-ev.LB)/nrm; if(stepd<=0) stepd=1.0/nrm;
            { double cap=2.0*(double)(budget-ev.LB+1); if(stepd*mx>cap) stepd=cap/mx; }      // no multiplier moves by more than twice the gap in one pass
            ts.gs.clear();          // reused below as the list of changed slots (for the dirty / volatile marks)
            for(int e: ts.cel){ auto& sl=eslots[e]; i64 sum=0; int big=-1; i64 bigv=-1; int base=(int)ts.gs.size();
                for(size_t q=0;q<sl.size();++q){ int id=C[sl[q].first].slotBase+sl[q].second; i64 inc=(i64)llround(stepd*ts.cdir[id]); sum+=inc; ts.gs.push_back({id,(int)(inc!=0)}); ts.incs.push_back(inc); i64 a=inc<0? -inc:inc; if(a>bigv){ bigv=a; big=(int)q; } }
                size_t ib=ts.incs.size()-sl.size(); ts.incs[ib+big]-=sum;           // exact zero sum per element
                for(size_t q=0;q<sl.size();++q){ int id=ts.gs[base+q].first; i64 o=nd.lam[id], nw=o+ts.incs[ib+q]; nd.lam[id]=nw; ts.gs[base+q].second=1;
                    i64& sa=ts.sumAbs[slotBlock[id]]; sa+=(nw<0? -nw:nw)-(o<0? -o:o); if(sa>LAMSUM_LIMIT) over=true; }
            }
            ts.incs.clear();
        } else {
        i64 step=(i64)((target-ev.LB)/gg); if(step<1) step=1;
        for(auto& g: ts.gs){ i64 o=nd.lam[g.first], nw=o+step*g.second; nd.lam[g.first]=nw; i64& sa=ts.sumAbs[slotBlock[g.first]]; sa+=(nw<0? -nw:nw)-(o<0? -o:o); if(sa>LAMSUM_LIMIT) over=true; }
        }
        if(over) break;       // multiplier bound: stop here; the best multipliers seen (within the bound) are restored below
        if(INCR) for(auto& g: ts.gs) ts.dirty[slotBlock[g.first]]=1;
        if(INCR>=2) for(auto& g: ts.gs){ int bq=slotBlock[g.first]; const CBlock& cb=C[bq]; if(cb.isList) continue; int j=cb.dpOf[g.first-cb.slotBase]; if(j<0) continue;
            DPC& d=ts.dpc[bq]; if(d.init && !d.vol[j]){ d.vol[j]=1; ++d.nvol; d.valid=false; } }
    }
    nd.lam=ts.bestLam;
    if(INCR==3) for(int e=0;e<F;++e){ i64 su=0; for(auto& sl: eslots[e]) su+=nd.lam[C[sl.first].slotBase+sl.second];
        if(su!=elemCost[e]){ fprintf(stderr,"INTERNAL ERROR: multipliers of element %d do not sum to its cost\n",felem[e]); abort(); } }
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
            c.dpOf.assign(m,-1); for(size_t j=0;j<c.dpIdx.size();++j) c.dpOf[c.dpIdx[j]]=(int)j;
            d.R=(int)tgt; d.Rdig.assign(c.E,0); { int r=d.R; for(int i=0;i<c.E;++i){ d.Rdig[i]=r%c.p; r/=c.p; } }
            d.slotBase=c.slotBase;
        }
    }
    slotBlock.assign(NS,0); slotElem.assign(NS,0); for(size_t ci=0;ci<C.size();++ci) for(size_t k=0;k<C[ci].el.size();++k){ slotBlock[C[ci].slotBase+k]=(int)ci; slotElem[C[ci].slotBase+k]=C[ci].el[k]; }
    root.fix=rootFix; root.lam.assign(NS,0); root.alive.assign(AW,0); root.depth=0; root.weight=1.0;
    elemCost.assign(F,0); for(auto& c: C) for(size_t k=0;k<c.el.size();++k) elemCost[c.el[k]]+=c.lam0[k];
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
// ---- exact equality of reciprocal sums by residues modulo four primes just below 2^61 (all > K):
// for disjoint P, Q in [2..K] put L = prod of the elements, M = sum_P L/x - sum_Q L/x (an integer, |M| < (|P|+|Q|) K^(|P|+|Q|)).
// sum_P inv(x) == sum_Q inv(x) modulo each prime  <=>  M == 0 modulo their product m; if (|P|+|Q|) K^(|P|+|Q|) <= m then M = 0.
static u64 HP[4]; static std::vector<u64> hinv[4];
static inline u64 mulmod(u64 a,u64 b,u64 m){ return (u64)((unsigned __int128)a*b%m); }
static u64 powmod(u64 a,u64 e,u64 m){ u64 r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1; } return r; }
static bool isPrime64(u64 n){
    static const u64 bs[12]={2,3,5,7,11,13,17,19,23,29,31,37};      // deterministic Miller-Rabin for n < 3.3e24
    if(n<2) return false; for(u64 p: bs){ if(n%p==0) return n==p; }
    u64 d=n-1; int s=0; while(!(d&1)){ d>>=1; ++s; }
    for(u64 a: bs){ u64 x=powmod(a,d,n); if(x==1||x==n-1) continue; bool comp=true; for(int i=1;i<s;++i){ x=mulmod(x,x,n); if(x==n-1){ comp=false; break; } } if(comp) return false; }
    return true;
}
static void initHash(){
    u64 c=(1ULL<<61); int k=0; while(k<4){ --c; if(isPrime64(c)) HP[k++]=c; }
    for(int i=0;i<4;++i){ hinv[i].assign(K+1,0); hinv[i][1]=1; for(int x=2;x<=K;++x) hinv[i][x]=HP[i]-mulmod(HP[i]/x,hinv[i][HP[i]%x],HP[i]); }
}
// largest symmetric difference for which equality of the four residues proves equality of the sums
static int maxExactDiff(){ double lk=std::log2((double)K); int sd=1; while((sd+1)*lk+std::log2((double)(sd+1))+1.0 < 243.0) ++sd; return sd; }

// ---- generation of the dominance clauses from the relations with at most 4 terms
//   1/a = 1/b + 1/c,   1/a = 1/b + 1/c + 1/d   (P = {a}, Q the right-hand side: Q has more elements)
//   1/a + 1/b = 1/c + 1/d with c + d < a + b    (P = {a,b}, Q = {c,d})
// P may only use elements that are free or fixed into E, Q elements that are free or fixed out of E (and not K
// in witness mode).  Every relation is verified with exact integer arithmetic before it is used.
static bool clauseEmpty=false; static size_t relCount[3]={0,0,0};
struct Rel { int np; int x[4]; };
static std::string RELCACHE="";   // relcache=FILE: the exchange relations of the instance (independent of any fixings) are computed once and re-used
static u64 admHash(){ u64 h=1469598103934665603ULL; for(int x=1;x<=K;++x){ h^=(u64)(adm[x]? x:0)+(needK? 0x9e3779b97f4a7c15ULL:0); h*=1099511628211ULL; } return h; }
static bool loadRels(const std::string& fn,std::vector<Rel>& rels){
    FILE* f=fopen(fn.c_str(),"rb"); if(!f) return false;
    u64 h[4]; if(fread(h,8,4,f)!=4 || h[0]!=0x4546524CULL || h[1]!=(u64)K || h[2]!=admHash()){ fprintf(stderr,"relation cache %s does not match this instance -- refusing\n",fn.c_str()); exit(3); }
    rels.resize(h[3]); bool ok= h[3]==0 || fread(rels.data(),sizeof(Rel),h[3],f)==h[3]; fclose(f);
    if(!ok){ fprintf(stderr,"relation cache %s is truncated -- refusing\n",fn.c_str()); exit(3); }
    return true;
}
static void saveRels(const std::string& fn,const std::vector<Rel>& rels){
    char tmp[600]; snprintf(tmp,sizeof tmp,"%s.tmp%d",fn.c_str(),(int)getpid()); FILE* f=fopen(tmp,"wb"); if(!f){ fprintf(stderr,"cannot write %s\n",tmp); exit(3); }
    u64 h[4]={0x4546524CULL,(u64)K,admHash(),(u64)rels.size()}; fwrite(h,8,4,f); if(!rels.empty()) fwrite(rels.data(),sizeof(Rel),rels.size(),f);
    if(fclose(f)!=0){ fprintf(stderr,"write error on %s\n",tmp); exit(3); } rename(tmp,fn.c_str());
}
// All exchange relations 1/a = 1/c+1/d, 1/a = 1/b+1/c+1/d, 1/a+1/b = 1/c+1/d (c+d < a+b) with the left side in PI and the
// right side in QO; every relation is verified in exact integer arithmetic (the hash is only a prefilter).
static void findRelations(const std::vector<int>& PI,const std::vector<int>& QO,std::vector<Rel>& rels){
    const int NBK=16; const u64 p=HP[0]; const std::vector<u64>& iv=hinv[0];
    std::vector<std::vector<Rel>> found(NBK);
    #pragma omp parallel for schedule(dynamic,1) num_threads(THREADS)
    for(int bk=0;bk<NBK;++bk){
        struct Ent { u64 h; int c,d; };
        std::vector<Ent> SQ; SQ.reserve((size_t)QO.size()*QO.size()/2/NBK+1024);
        for(size_t i=0;i<QO.size();++i){ u64 hi=iv[QO[i]]; for(size_t j=i+1;j<QO.size();++j){ u64 s=hi+iv[QO[j]]; if(s>=p) s-=p; if((int)(s&(NBK-1))==bk) SQ.push_back({s,QO[i],QO[j]}); } }
        std::sort(SQ.begin(),SQ.end(),[](const Ent& a,const Ent& b){ return a.h<b.h; });
        const size_t BMW=(size_t)1<<22; std::vector<u64> bm(BMW,0);         // 2^28-bit prefilter
        auto bidx=[&](u64 h){ return (h>>4)&(((u64)1<<28)-1); };
        for(auto& e: SQ){ u64 t=bidx(e.h); bm[t>>6]|=1ULL<<(t&63); }
        auto range=[&](u64 h,size_t& lo,size_t& hi)->bool{ u64 t=bidx(h); if(!(bm[t>>6]>>(t&63)&1)) return false;
            lo=std::lower_bound(SQ.begin(),SQ.end(),h,[](const Ent& a,u64 v){ return a.h<v; })-SQ.begin(); hi=lo; while(hi<SQ.size() && SQ[hi].h==h) ++hi; return hi>lo; };
        std::vector<Rel>& out=found[bk]; size_t lo,hi;
        typedef unsigned __int128 u128;
        for(int a: PI){
            u64 ha=iv[a];
            if((int)(ha&(NBK-1))==bk && range(ha,lo,hi)) for(size_t t=lo;t<hi;++t){ int c=SQ[t].c,d=SQ[t].d; if((u128)(c+d)*a==(u128)c*d) out.push_back({1,{a,c,d,0}}); }
            // 1/a = 1/b + 1/c + 1/d with b < c < d: then a < b < 3a
            for(size_t j=std::upper_bound(QO.begin(),QO.end(),a)-QO.begin(); j<QO.size() && QO[j]<3*a; ++j){ int b=QO[j]; u64 s=ha+p-iv[b]; if(s>=p) s-=p; if((int)(s&(NBK-1))!=bk) continue;
                if(range(s,lo,hi)) for(size_t t=lo;t<hi;++t){ int c=SQ[t].c,d=SQ[t].d; if(c<=b) continue; if((u128)b*c*d==(u128)a*((u128)c*d+(u128)b*d+(u128)b*c)) out.push_back({1,{a,b,c,d}}); } }
        }
        for(size_t i=0;i<PI.size();++i){ int a=PI[i]; u64 ha=iv[a]; for(size_t j=i+1;j<PI.size();++j){ int b=PI[j]; u64 s=ha+iv[b]; if(s>=p) s-=p; if((int)(s&(NBK-1))!=bk) continue;
            if(range(s,lo,hi)) for(size_t t=lo;t<hi;++t){ int c=SQ[t].c,d=SQ[t].d; if(c==a||c==b||d==a||d==b) continue; if(c+d>=a+b) continue;
                if((u128)(a+b)*c*d==(u128)(c+d)*a*b) out.push_back({2,{a,b,c,d}}); } } }
    }
    rels.clear(); for(auto& v: found) rels.insert(rels.end(),v.begin(),v.end());
}
static void genClauses(const std::vector<signed char>& fixA){
    // Without a cache: relations with left side among the elements that may be in E (fixA >= 0) and right side among those that
    // may be outside (fixA <= 0).  With relcache=: the relations over all candidates are computed once (or loaded) and then
    // filtered by exactly the same condition, which gives the same set of relations.  K is never put into E in mode witness.
    std::vector<Rel> rels;
    if(RELCACHE.empty()){
        std::vector<int> PI, QO;
        for(int x=2;x<=K;++x){ if(!adm[x]||slots[x].empty()) continue; if(fixA[x]>=0) PI.push_back(x); if(fixA[x]<=0 && !(needK && x==K)) QO.push_back(x); }
        findRelations(PI,QO,rels);
    } else {
        std::vector<Rel> all;
        if(!loadRels(RELCACHE,all)){
            std::vector<int> PI, QO;
            for(int x=2;x<=K;++x){ if(!adm[x]||slots[x].empty()) continue; if(!(needK && x==K)) PI.push_back(x); if(!(needK && x==K)) QO.push_back(x); }
            findRelations(PI,QO,all); saveRels(RELCACHE,all);
            if(VERBOSE) fprintf(stderr,"relation cache %s written: %zu relations over %zu candidates\n",RELCACHE.c_str(),all.size(),PI.size());
        }
        for(auto& r: all){ bool ok=true; for(int i=0;i<4 && ok;++i){ int x=r.x[i]; if(!x) continue; if(i<r.np){ if(fixA[x]<0) ok=false; } else { if(fixA[x]>0) ok=false; } } if(ok) rels.push_back(r); }
    }
    std::vector<std::vector<Rel>> found(1); found[0].swap(rels);
    std::vector<std::vector<int>> cls;
    for(auto& v: found) for(auto& r: v){
        relCount[ r.np==2? 2 : (r.x[3]? 1:0) ]++;
        std::vector<int> lits;
        for(int i=0;i<4;++i){ int x=r.x[i]; if(!x) continue; bool isP=(i<r.np);
            if(isP){ if(fixA[x]==0) lits.push_back(2*fid[x]); }           // "x not in E"; false when x is fixed in
            else   { if(fixA[x]==0) lits.push_back(2*fid[x]+1); } }       // "x in E"; false when x is fixed out
        std::sort(lits.begin(),lits.end());
        if(lits.empty()) clauseEmpty=true;
        cls.push_back(std::move(lits));
    }
    std::sort(cls.begin(),cls.end()); cls.erase(std::unique(cls.begin(),cls.end()),cls.end());
    clStart.assign(1,0); clLit.clear();
    for(auto& c: cls){ for(int l: c) clLit.push_back(l); clStart.push_back((int)clLit.size()); }
    buildOcc();
}
// options of list block ci that violate a clause all of whose elements belong to the block are removed
static size_t clauseFilterOptions(int ci,std::vector<std::vector<int>>& opts){
    if(clStart.size()<2) return 0;
    CBlock& c=C[ci]; int m=c.el.size();
    static std::vector<int> pos; if((int)pos.size()!=F) pos.assign(F,-1);
    for(int k=0;k<m;++k) pos[c.el[k]]=k;
    std::vector<int> cand;
    for(int k=0;k<m;++k){ int e=c.el[k]; for(int t=occInStart[e];t<occInStart[e+1];++t) cand.push_back(occIn[t]); for(int t=occOutStart[e];t<occOutStart[e+1];++t) cand.push_back(occOut[t]); }
    std::sort(cand.begin(),cand.end()); cand.erase(std::unique(cand.begin(),cand.end()),cand.end());
    std::vector<int> inside;
    for(int cl: cand){ bool all=true; for(int u=clStart[cl];u<clStart[cl+1];++u) if(pos[clLit[u]>>1]<0){ all=false; break; } if(all) inside.push_back(cl); }
    size_t removed=0;
    if(!inside.empty()){
        std::vector<char> in(m,0); std::vector<std::vector<int>> out; out.reserve(opts.size());
        for(auto& o: opts){
            for(int k: o) in[k]=1;
            bool viol=false;
            for(int cl: inside){ bool sat=false; for(int u=clStart[cl];u<clStart[cl+1];++u){ int l=clLit[u]; bool v=in[pos[l>>1]]; if(v==(bool)(l&1)){ sat=true; break; } } if(!sat){ viol=true; break; } }
            for(int k: o) in[k]=0;
            if(viol) ++removed; else out.push_back(std::move(o));
        }
        opts.swap(out);
    }
    for(int k=0;k<m;++k) pos[c.el[k]]=-1;
    return removed;
}
// equal-sum classes: of two options with exactly equal reciprocal sums the one with fewer elements (or as many
// elements and a larger sum of elements) cannot be the block part of the canonical solution.
static size_t canonicalize(int ci,std::vector<std::vector<int>>& opts){
    CBlock& c=C[ci]; size_t n=opts.size(); if(n<2) return 0;
    struct Key { u64 h[4]; int size; long long sx; int idx; };
    std::vector<Key> ks(n);
    for(size_t i=0;i<n;++i){ Key& k=ks[i]; k.h[0]=k.h[1]=k.h[2]=k.h[3]=0; k.size=opts[i].size(); k.sx=0; k.idx=(int)i; std::sort(opts[i].begin(),opts[i].end());
        for(int t: opts[i]){ int x=felem[c.el[t]]; k.sx+=x; for(int j=0;j<4;++j){ k.h[j]+=hinv[j][x]; if(k.h[j]>=HP[j]) k.h[j]-=HP[j]; } } }
    std::sort(ks.begin(),ks.end(),[](const Key& a,const Key& b){ for(int j=0;j<4;++j) if(a.h[j]!=b.h[j]) return a.h[j]<b.h[j]; if(a.size!=b.size) return a.size>b.size; if(a.sx!=b.sx) return a.sx<b.sx; return a.idx<b.idx; });
    int maxsd=maxExactDiff(); std::vector<char> kill(n,0); size_t removed=0;
    for(size_t i=0;i<n;){
        size_t j=i+1; while(j<n && ks[j].h[0]==ks[i].h[0] && ks[j].h[1]==ks[i].h[1] && ks[j].h[2]==ks[i].h[2] && ks[j].h[3]==ks[i].h[3]) ++j;
        const std::vector<int>& rep=opts[ks[i].idx];
        for(size_t t=i+1;t<j;++t){
            if(!(ks[t].size<ks[i].size || (ks[t].size==ks[i].size && ks[t].sx>ks[i].sx))) continue;      // strictly worse key only
            const std::vector<int>& o=opts[ks[t].idx]; size_t a=0,b=0; int sd=0;
            while(a<rep.size()||b<o.size()){ if(b>=o.size()||(a<rep.size()&&rep[a]<o[b])){ ++sd; ++a; } else if(a>=rep.size()||o[b]<rep[a]){ ++sd; ++b; } else { ++a; ++b; } }
            if(sd<=maxsd){ kill[ks[t].idx]=1; ++removed; }
        }
        i=j;
    }
    if(removed){ std::vector<std::vector<int>> out; out.reserve(n-removed); for(size_t i=0;i<n;++i) if(!kill[i]) out.push_back(std::move(opts[i])); opts.swap(out); }
    return removed;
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
static int BRANCHRULE=0, SBK=0, SBIT=8, ONLY=-1;
static double SLIMIT=1e18, Tsearch=0;   // slimit=SEC: wall-time limit of the search phase only (the root model is always completed)
static int DUMPREL=-1;   // dumprel=R (with dumpfix=): write only the open nodes of depth <= (minimal open depth)+R and remove them from the checkpoint
static u64 NODELIMIT=0;   // nodelimit=N: stop (UNDECIDED, checkpoint) after N nodes -- used by the split tests
static std::string FIXFILE="", DUMPFIX="";   // fixfile=: extra fixings (sub-problem of an open node); dumpfix=DIR: write the open nodes of the checkpoint as fix files
static std::vector<int> gpfE;   // largest prime factor of each free element (branching rules 3..5)
static void initGpf(){ std::vector<int> g(K+1,1); for(int p=2;p<=K;++p) if(g[p]==1) for(int m=p;m<=K;m+=p) g[m]=p; gpfE.resize(F); for(int e=0;e<F;++e) gpfE[e]=g[felem[e]]; }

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
        else if(BRANCHRULE==3){ a=((i128)gpfE[e]<<64)+(a>>20); }                      // largest prime factor first (all free elements)
        else if(BRANCHRULE==4){ if(!dis) continue; a=((i128)gpfE[e]<<64)+(a>>20); }  // the same among the disagreeing elements
        else if(BRANCHRULE==5){ if(!dis) continue; a=((i128)(1000000-gpfE[e])<<64)+(a>>20); } // smallest largest-prime-factor first
        if(a>bestA || (a==bestA && b>bestB)){ bestA=a; bestB=b; bestE=e; inFirst=(rin<=rout); }
    }
    if(SBK>1 && bestE>=0){
        // strong branching (exact: it only chooses the branching element, or closes children by the bound):
        // the SBK candidates with the largest guaranteed gain are evaluated with SBIT subgradient passes per child.
        struct Cand { i128 a,b; int e; bool inF; };
        std::vector<Cand> cs;
        for(int e=0;e<F;++e){
            if(nd.fix[e]) continue; auto& sl=eslots[e];
            int su=0; i128 rin=0, rout=0;
            for(auto& s: sl){ int sid=C[s.first].slotBase+s.second; su+=ts.used[sid]; rin+=ts.pin[sid]-ts.val[s.first]; rout+=ts.pout[sid]-ts.val[s.first]; }
            if(su==0 || su==(int)sl.size()) continue;
            cs.push_back({ rin<rout? rin:rout, rin<rout? rout:rin, e, rin<=rout });
        }
        int kk=std::min((int)cs.size(),SBK);
        std::partial_sort(cs.begin(),cs.begin()+kk,cs.end(),[](const Cand& x,const Cand& y){ return x.a!=y.a? x.a>y.a : x.b>y.b; });
        i64 bestScore=-1, bestSum=-1; int bi=-1; Node bestA, bestB; bool bestOkA=false, bestOkB=false;
        for(int i=0;i<kk;++i){
            int e=cs[i].e; int first= cs[i].inF? 1:-1;
            Node a=nd, b=nd; a.depth=b.depth=nd.depth+1; a.weight=b.weight=nd.weight/2;
            ts.q.clear(); a.fix[e]=(signed char)first; ts.q.push_back(e); bool okA=propagate(a,ts);
            ts.q.clear(); b.fix[e]=(signed char)(-first); ts.q.push_back(e); bool okB=propagate(b,ts);
            i64 la=INF, lb=INF;
            if(okA){ int st2=optimizeNode(a,SBIT,ts,la); if(st2==ST_SOLUTION){ recordSolution(a,ts); if(found) return; } if(st2==ST_CLOSED){ okA=false; la=INF; } }
            if(okB){ int st2=optimizeNode(b,SBIT,ts,lb); if(st2==ST_SOLUTION){ recordSolution(b,ts); if(found) return; } if(st2==ST_CLOSED){ okB=false; lb=INF; } }
            i64 ga= okA? std::max<i64>(0,la-LB) : budget-LB+1, gb= okB? std::max<i64>(0,lb-LB) : budget-LB+1;
            i64 score=std::min(ga,gb), sum=ga/2+gb/2;
            if(score>bestScore || (score==bestScore && sum>bestSum)){ bestScore=score; bestSum=sum; bi=i; bestA=std::move(a); bestB=std::move(b); bestOkA=okA; bestOkB=okB; }
            if(!okA || !okB) break;      // one side closes: take this element at once
        }
        ++branched;
        if(bestOkB) out.push_back(std::move(bestB)); else addDone(nd.weight/2);
        if(bestOkA) out.push_back(std::move(bestA)); else addDone(nd.weight/2);
        return;
    }
    if(bestE<0){ for(int e=0;e<F && bestE<0;++e) if(!nd.fix[e]) bestE=e; }
    if(bestE<0){ // everything fixed: the evaluation above was consistent or infeasible; nothing left
        addDone(nd.weight); ++closedBound; return; }
    ++branched;
    if(DIAG>=3){ int nf=0; for(int e=0;e<F;++e) if(!nd.fix[e]) ++nf; double unit=(double)ONE/K;
        std::lock_guard<std::mutex> lk(outMu); fprintf(stderr,"DIAG3 depth=%d gap=%.4f free=%d branch x=%d min-regret=%.4f max-regret=%.4f first=%s\n",nd.depth,(double)(budget-LB)/unit,nf,felem[bestE],(double)bestA/unit,(double)bestB/unit,inFirst?"in":"out"); }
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
        if(NODELIMIT && nodes.load()>=NODELIMIT){ timeUp=true; stopAll=true; }
        if(wallNow()-Tsearch>SLIMIT){ timeUp=true; stopAll=true; }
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
    wv(f,clStart); wv(f,clLit);
    fclose(f); rename(tmp.c_str(),fn.c_str());
}
static bool loadModel(const std::string& fn){
    FILE* f=fopen(fn.c_str(),"rb"); if(!f) return false;
    u64 h[6]; if(fread(h,8,6,f)!=6 || h[0]!=0x45464D4FULL || h[1]!=(u64)K || h[2]!=(u64)needK){ fprintf(stderr,"model file %s does not match -- refusing\n",fn.c_str()); exit(3); }
    F=(int)h[3]; C.assign(h[4],CBlock()); budgetBase=(i64)h[5];
    bool ok=rv(f,felem) && rv(f,rootInE); rootFix.resize(F); ok=ok && fread(rootFix.data(),1,F,f)==(size_t)F;
    for(auto& c: C){ int hd[5]; ok=ok && fread(hd,4,5,f)==5; c.p=hd[0]; c.E=hd[1]; c.q=hd[2]; c.tgt0=hd[3]; c.isList=hd[4];
        ok=ok && rv(f,c.el) && rv(f,c.lam0) && rv(f,c.coef) && rv(f,c.lvl) && rv(f,c.lc) && rv(f,c.optStart) && rv(f,c.optEl); c.nOpt= c.isList? (int)c.optStart.size()-1 : 0; }
    ok=ok && rv(f,clStart) && rv(f,clLit);
    fclose(f); if(!ok){ fprintf(stderr,"model file %s is truncated -- refusing\n",fn.c_str()); exit(3); }
    buildOcc();
    fid.assign(K+1,-1); for(int e=0;e<F;++e) fid[felem[e]]=e;
    return true;
}
static double cpuNow(){ struct rusage ru; getrusage(RUSAGE_SELF,&ru); return ru.ru_utime.tv_sec+ru.ru_utime.tv_usec*1e-6+ru.ru_stime.tv_sec+ru.ru_stime.tv_usec*1e-6; }

int main(int argc,char** argv){
    if(argc<4){ fprintf(stderr,"usage: ef witness|prove TARGET K [out=PREFIX] [threads=T] [tlimit=SEC] [listcap=N] [nodeiters=N] [reiters=N] [rounds=N] [branch=R] [nocanon=1] [nolist=1] [quiet=1]\n"); return 1; }
    std::string mode=argv[1]; std::string tstr=argv[2]; int K_=atoi(argv[3]);
    i64 ta, tb=1; { size_t sl=tstr.find('/'); std::string sa=tstr.substr(0,sl), sb= sl==std::string::npos? std::string("1") : tstr.substr(sl+1);
        // numerator and denominator must fit comfortably in 64 bits (at most 18 digits)
        if(sa.empty()||sb.empty()||sa.size()>18||sb.size()>18||sa.find_first_not_of("0123456789")!=std::string::npos||sb.find_first_not_of("0123456789")!=std::string::npos){ fprintf(stderr,"bad target %s (need a/b with at most 18 digits each)\n",tstr.c_str()); return 1; }
        ta=atoll(sa.c_str()); tb=atoll(sb.c_str()); if(tb<=0||ta<=0){ fprintf(stderr,"bad target %s\n",tstr.c_str()); return 1; } }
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
        else if(a.rfind("incr=",0)==0) INCR=atoi(a.c_str()+5);
        else if(a.rfind("cfm=",0)==0) CFM=atoi(a.c_str()+4);
        else if(a.rfind("cfmg=",0)==0) CFMG=atof(a.c_str()+5);
        else if(a.rfind("d0c=",0)==0) D0C=atoi(a.c_str()+4);
        else if(a.rfind("stallc=",0)==0) STALLC=atoi(a.c_str()+7);
        else if(a.rfind("grow=",0)==0) GROW=atoi(a.c_str()+5);
        else if(a.rfind("sb=",0)==0) SBK=atoi(a.c_str()+3);
        else if(a.rfind("sbit=",0)==0) SBIT=atoi(a.c_str()+5);
        else if(a.rfind("only=",0)==0) ONLY=atoi(a.c_str()+5);
        else if(a.rfind("nodelimit=",0)==0) NODELIMIT=strtoull(a.c_str()+10,0,10);
        else if(a.rfind("slimit=",0)==0) SLIMIT=atof(a.c_str()+7);
        else if(a.rfind("dumprel=",0)==0) DUMPREL=atoi(a.c_str()+8);
        else if(a.rfind("relcache=",0)==0) RELCACHE=a.substr(9);
        else if(a.rfind("fixfile=",0)==0) FIXFILE=a.substr(8);
        else if(a.rfind("dumpfix=",0)==0) DUMPFIX=a.substr(8);
        else if(a.rfind("nocanon=",0)==0) NOCANON=atoi(a.c_str()+8);
        else if(a.rfind("nolist=",0)==0) NOLIST=atoi(a.c_str()+7);
        else if(a.rfind("nojoin=",0)==0) NOJOIN=atoi(a.c_str()+7);
        else if(a.rfind("nodom=",0)==0) NODOM=atoi(a.c_str()+6);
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
    initHash();
    // ---------------- root model: phase A, compact model, option lists, joins
    Node root; std::string fnM=PREFIX+".model"; bool haveM=false;
    if(!PREFIX.empty()) haveM=loadModel(fnM);
    if(!haveM){
        // ---- phase A
        scrA.resize(THREADS); orderA.resize(B.size()); for(size_t i=0;i<B.size();++i) orderA[i]=i;
        std::sort(orderA.begin(),orderA.end(),[&](int a,int b){ return B[a].fwdSize>B[b].fwdSize; });
        std::vector<signed char> fixRoot(K+1,0); if(needK) fixRoot[K]=-1;
        if(!FIXFILE.empty()){   // sub-problem: additional fixings "x v" (v=+1: x in E, i.e. not in the set; v=-1: x not in E, i.e. in the set)
            FILE* ff=fopen(FIXFILE.c_str(),"r"); if(!ff){ fprintf(stderr,"cannot read fixfile %s\n",FIXFILE.c_str()); return 1; }
            char line[256]; int nfx=0; bool contra=false;
            while(fgets(line,sizeof line,ff)){ if(line[0]=='#'||line[0]=='\n') continue; int x,v; if(sscanf(line,"%d %d",&x,&v)!=2 || x<2 || x>K || (v!=1&&v!=-1)){ fprintf(stderr,"bad line in fixfile: %s",line); return 1; }
                if(!adm[x] || slots[x].empty()){ if(v==1) contra=true; continue; }      // a non-candidate can never be excluded (it is not in U)
                if(fixRoot[x]==-v) contra=true; fixRoot[x]=(signed char)v; ++nfx; }
            fclose(ff);
            if(VERBOSE) fprintf(stderr,"fixfile %s: %d fixings\n",FIXFILE.c_str(),nfx);
            if(contra){ printf("%s NONE (the fixings of the fixfile are contradictory) nodes=0\n",tag); return 0; }
        }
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
        if(!NODOM){
            double tg=wallNow(); genClauses(fixRoot);
            if(VERBOSE) fprintf(stderr,"dominance: relations 1->2: %zu, 1->3: %zu, 2->2: %zu; clauses over free elements: %zu (%zu literals) t=%.1fs\n",relCount[0],relCount[1],relCount[2],clStart.size()-1,clLit.size(),wallNow()-tg);
            if(clauseEmpty){ printf("%s NONE (a dominance clause is violated by the root fixings: no canonical solution) nodes=1\n",tag); return 0; }
        }
        // ---- root tightening rounds
        TS ts; size_t removedCanon=0; i64 LB=LBA;
        for(int round=0; round<ROOTROUNDS; ++round){
            finalizeModel(root); ts.init(); ts.q.clear();
            bool okr=clauseInit(root,ts.q); for(size_t ci=0;ci<C.size() && okr;++ci) if(C[ci].isList) okr=refreshBlock(root,(int)ci,ts);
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
                // (b) dominance: clause filter and equal-sum classes
                if(!dead){
                    for(size_t ci=0;ci<C.size();++ci) if(C[ci].isList){ auto o=getOptions(C[ci]); size_t r=0; if(!NODOM) r+=clauseFilterOptions((int)ci,o); if(!NOCANON) r+=canonicalize((int)ci,o); if(r){ removedCanon+=r; if(o.empty()) dead=true; setOptions(C[ci],o); } }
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
        finalizeModel(root); initGpf(); TS ts; ts.init(); ts.q.clear();
        bool okr=clauseInit(root,ts.q); for(size_t ci=0;ci<C.size() && okr;++ci) if(C[ci].isList) okr=refreshBlock(root,(int)ci,ts);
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
        if(DIAG==6){   // timing split of one pass: DP blocks versus list blocks
            double t0=wallNow(); i64 sink=0; int R=300;
            for(int r=0;r<R;++r) for(size_t ci=0;ci<C.size();++ci) if(!C[ci].isList){ int sb=C[ci].slotBase; sink+=evalBlock((int)ci,root,&ts.used[sb],nullptr,nullptr,ts); }
            double t1=wallNow();
            for(int r=0;r<R;++r) for(size_t ci=0;ci<C.size();++ci) if(C[ci].isList){ int sb=C[ci].slotBase; sink+=evalBlock((int)ci,root,&ts.used[sb],nullptr,nullptr,ts); }
            double t2=wallNow();
            for(int r=0;r<R;++r) for(size_t ci=0;ci<C.size();++ci) if(!C[ci].isList){ int sb=C[ci].slotBase; sink+=evalBlock((int)ci,root,&ts.used[sb],&ts.pin[sb],&ts.pout[sb],ts); }
            double t3=wallNow();
            for(int r=0;r<R;++r) for(size_t ci=0;ci<C.size();++ci) if(C[ci].isList){ int sb=C[ci].slotBase; sink+=evalBlock((int)ci,root,&ts.used[sb],&ts.pin[sb],&ts.pout[sb],ts); }
            double t4=wallNow(); i128 gg; 
            for(int r=0;r<R;++r) sink+=subgrad(root,ts,gg);
            double t5=wallNow();
            fprintf(stderr,"DIAG6 per pass: DP blocks %.3f ms, list blocks %.3f ms; with marginals: DP %.3f ms, list %.3f ms; subgrad %.3f ms (sink %lld)\n",(t1-t0)/R*1e3,(t2-t1)/R*1e3,(t3-t2)/R*1e3,(t4-t3)/R*1e3,(t5-t4)/R*1e3,(long long)sink);
            for(size_t ci=0;ci<C.size();++ci) if(!C[ci].isList){ int sb=C[ci].slotBase; double a=wallNow(); for(int r=0;r<R;++r) sink+=evalBlock((int)ci,root,&ts.used[sb],nullptr,nullptr,ts); fprintf(stderr," %d:%.1fus",C[ci].p,(wallNow()-a)/R*1e6); }
            fprintf(stderr,"\n"); return 0;
        }
        if(DIAG>=2){   // regrets of the alive options at the root multipliers (units of 1/K)
            Ev ev=evalNode(root,ts,true); double unit=(double)ONE/K;
            fprintf(stderr,"DIAG2 LB gap=%.4f\n",(double)(budget-ev.LB)/unit);
            for(size_t ci=0;ci<C.size();++ci){ CBlock& c=C[ci]; if(!c.isList) continue; const i64* lam=&root.lam[c.slotBase];
                fprintf(stderr,"DIAG2 block %d:",c.p);
                for(int o=0;o<c.nOpt;++o) if(root.alive[c.aliveBase+(o>>6)]>>(o&63)&1){ i64 cost=0; for(int t=c.optStart[o];t<c.optStart[o+1];++t) cost+=lam[c.optEl[t]]; fprintf(stderr," %.3f",(double)(cost-ts.val[ci])/unit); }
                fprintf(stderr,"\n"); }
        }
        if(DIAG==4||DIAG==5){   // strong-branching experiment at the root
            i64 LB0; optimizeNode(root,300,ts,LB0); Ev ev=evalNode(root,ts,true); LB0=ev.LB; double unit=(double)ONE/K; i128 gg; subgrad(root,ts,gg);
            struct Cd { int e; double rin,rout; int dis; }; std::vector<Cd> cds;
            for(int e=0;e<F;++e){ if(root.fix[e]) continue; auto& sl=eslots[e]; int su=0; i128 rin=0,rout=0;
                for(auto& s: sl){ int sid=C[s.first].slotBase+s.second; su+=ts.used[sid]; rin+=ts.pin[sid]-ts.val[s.first]; rout+=ts.pout[sid]-ts.val[s.first]; }
                cds.push_back({e,(double)rin/unit,(double)rout/unit,(su!=0&&su!=(int)sl.size())? 1 : (su? 2:0)}); }
            fprintf(stderr,"DIAG4 root gap=%.4f candidates=%zu\n",(double)(budget-LB0)/unit,cds.size());
            for(auto& cd: cds) if(cd.dis==1){ int e=cd.e; fprintf(stderr,"DIAG5 x=%d rin=%.4f rout=%.4f blocks:",felem[e],cd.rin,cd.rout);
                for(auto& s: eslots[e]){ int sid=C[s.first].slotBase+s.second; fprintf(stderr," %d%s:%d(lam=%.3f)",C[s.first].p,C[s.first].isList?"L":"D",(int)ts.used[sid],(double)root.lam[sid]/unit); } fprintf(stderr,"\n"); }
            if(DIAG==5) cds.clear();
            std::mt19937 rng(12345); std::shuffle(cds.begin(),cds.end(),rng);
            int done=0;
            for(auto& cd: cds){ if(done>=240) break; ++done; double g[2];
                for(int side=0;side<2;++side){ Node ch=root; ts.q.clear(); ch.fix[cd.e]=(signed char)(side? -1:1); ts.q.push_back(cd.e); int nf0=0;
                    if(!propagate(ch,ts)){ g[side]=99; continue; }
                    i64 lb; int st=optimizeNode(ch,40,ts,lb); if(st==ST_CLOSED){ g[side]=99; continue; }
                    for(int e=0;e<F;++e) if(ch.fix[e] && !root.fix[e]) ++nf0;
                    g[side]=(double)(lb-LB0)/unit; (void)nf0; }
                int x=felem[cd.e]; int mp=1; for(int p: primes){ if(p>x) break; if(x%p==0) mp=p; }
                fprintf(stderr,"DIAG4 x=%d lpf=%d nblk=%zu dis=%d rin=%.4f rout=%.4f gainIn=%.4f gainOut=%.4f\n",x,mp,eslots[cd.e].size(),cd.dis,cd.rin,cd.rout,g[0],g[1]); }
        }
        hashMix(F); for(int e=0;e<F;++e){ hashMix(felem[e]); hashMix((u64)(rootFix[e]+2)); }
        for(auto& c: C){ hashMix(c.el.size()); hashMix(c.isList); if(c.isList){ hashMix(c.nOpt); for(int v: c.optEl) hashMix(v); } }
        hashMix(clLit.size()); for(int v: clLit) hashMix(v);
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
    if(!DUMPFIX.empty()){   // write open nodes as fix files over the original elements (all fixings valid in the node's subtree) and stop.
        // dumprel=R: only the nodes of depth <= dmin+R ("heavy" nodes); they are removed from the checkpoint and their weight is
        // booked as done there (they are continued as independent sub-problems by the driver, which records their weights).
        if(!resumed){ fprintf(stderr,"dumpfix: no checkpoint %s\n",fnC.c_str()); return 1; }
        std::vector<char> inRoot(K+1,0); for(int x: rootInE) inRoot[x]=1;
        int dmin=open.empty()? 0 : open.front().depth; size_t nd_=0; double moved=0; std::vector<Node> rest;
        for(size_t i=0;i<open.size();++i){ const Node& nd=open[open.size()-1-i];
            if(DUMPREL>=0 && nd.depth>dmin+DUMPREL){ rest.push_back(nd); continue; }
            char fn[512]; snprintf(fn,sizeof fn,"%s/node_%03zu.fix",DUMPFIX.c_str(),nd_);
            FILE* ff=fopen(fn,"w"); if(!ff){ fprintf(stderr,"cannot write %s\n",fn); return 1; }
            int nin=0,nout=0,nfree=0;
            fprintf(ff,"# target=%s K=%d open node %zu (deepest first) depth=%d weight=%.17g\n",tstr.c_str(),K,nd_,nd.depth,nd.weight);
            for(int x=2;x<=K;++x){ if(!adm[x]||slots[x].empty()) continue; int v; if(inRoot[x]) v=1; else if(fid[x]>=0) v=nd.fix[fid[x]]; else v=-1;
                if(v){ fprintf(ff,"%d %d\n",x,v); if(v>0) ++nin; else ++nout; } else ++nfree; }
            if(fclose(ff)!=0){ fprintf(stderr,"write error on %s\n",fn); return 1; }
            printf("node %zu depth=%d weight=%.17g in=%d out=%d free=%d file=%s\n",nd_,nd.depth,nd.weight,nin,nout,nfree,fn); moved+=nd.weight; ++nd_; }
        if(DUMPREL>=0){
            if(rest.empty()) remove(fnC.c_str());
            else { doneWeight+=moved; std::reverse(rest.begin(),rest.end()); saveCkpt(fnC,rest,cpu0,wall0); }
        }
        printf("dumped=%zu remaining=%zu moved_weight=%.17g\n",nd_,rest.size(),moved);
        return 0;
    }
    if(ONLY>=0){   // experiment mode: search only the ONLY-th deepest open node of the checkpoint; never writes a checkpoint
        if(ONLY>=(int)open.size()){ fprintf(stderr,"only=%d: no such open node\n",ONLY); return 1; }
        Node keep=std::move(open[open.size()-1-ONLY]); open.clear(); open.push_back(std::move(keep));
        fprintf(stderr,"EXPERIMENT (only=%d): subtree at depth %d, weight %.3e -- the result below is about this subtree only\n",ONLY,open[0].depth,open[0].weight);
        PREFIX.clear(); nodes=0; closedBound=0; branched=0; doneWeight=0; cpu0=0; wall0=0; T0wall=wallNow();
    }
    if(ONLY>=0 && DIAG==7){   // convergence of the node bound: gap after n subgradient passes (no filtering)
        TS ts; ts.init(); double unit=(double)ONE/K;
        for(int it: {200,800,3200,12800,51200}){ Node nd=open[0]; i64 LB; double t0=wallNow(); int st=optimizeNode(nd,it,ts,LB);
            fprintf(stderr,"DIAG7 iters=%d status=%d gap=%.4f t=%.2fs\n",it,st,(double)(budget-LB)/unit,wallNow()-t0); if(st!=ST_OPEN) break; }
        // with filtering rounds in between
        { Node nd=open[0]; i64 LB; bool ch; int st=ST_OPEN; double t0=wallNow();
          for(int r=0;r<40 && st==ST_OPEN;++r){ st=optimizeNode(nd,r==0?200:80,ts,LB); if(st!=ST_OPEN) break; st=filterNode(nd,ts,LB,ch); int nf=0; for(int e=0;e<F;++e) if(!nd.fix[e]) ++nf;
              fprintf(stderr,"DIAG7 round=%d status=%d gap=%.4f free=%d changed=%d t=%.2fs\n",r,st,(double)(budget-LB)/unit,nf,(int)ch,wallNow()-t0); if(!ch) break; } }
        return 0;
    }
    Tsearch=wallNow();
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
        if(ONLY>=0) printf("SUBTREE-ONLY-EXPERIMENT ");
        printf("%s NONE (all nodes closed) nodes=%llu branched=%llu maxdepth=%d passes=%llu cpu=%.1f wall=%.1f\n",tag,(unsigned long long)nodes.load(),(unsigned long long)branched.load(),maxDepth.load(),(unsigned long long)passes.load(),cpu,wall);
        if(!PREFIX.empty()) remove(fnC.c_str());
    }
    return 0;
}
