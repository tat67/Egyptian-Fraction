// core.h -- shared exact machinery for the A101877 solvers in this directory.
//
// Problem: decide whether some S subset of [1..K] (optionally with K in S) has sum_{x in S} 1/x = n.
// All arithmetic is exact integer arithmetic (64/128 bit); no floating point is used for decisions.
//
// Mathematics (same as a101877_v2.cpp; proofs in NOTES.md):
//  (1) For a prime p <= K with p^E <= K < p^(E+1), and x with p | x, v = v_p(x), u = x/p^v:
//        c_p(x) = p^(E-v) * u^(-1) mod p^E.
//      For S in [1..K]: v_p(sum_S 1/x) >= 0  iff  sum_{x in S, p|x} c_p(x) == 0 (mod p^E).
//  (2) Candidate set U (iterated per-prime subset-sum filter): every S with integral sum lies in U.
//  (3) Exclusion form: E = U \ S, Delta = sum_U 1/x - n; S works iff E is residue-fixing
//      (res_p(E) == res_p(U) for all p) and sum_E 1/x = Delta.  Residue-fixing sets have
//      sum_E 1/x in Delta + Z, so a residue-fixing E with sum < Delta + 1 is a solution.
//  (4) Costs are scaled by 2^FR: lo[x] = floor(2^FR/x), hi[x] = ceil(2^FR/x);
//      Dhi = sum_U hi[x] - n*2^FR >= 2^FR*Delta.  Any solution E has sum_{x in E} lo[x] <= Dhi.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <algorithm>
#include <chrono>
typedef long long i64; typedef unsigned long long u64; typedef __int128 i128;
static const int FR = 48;
static const i64 ONE = 1LL << FR;
static const i64 INF = (i64)4000000000000000000LL;

static i64 modinv(i64 a, i64 m){ i64 r0=m, r1=((a%m)+m)%m, s0=0, s1=1; while(r1){ i64 q=r0/r1, t=r0-q*r1; r0=r1; r1=t; t=s0-q*s1; s0=s1; s1=t; } if(r0!=1) return -1; s0%=m; if(s0<0) s0+=m; return s0; }

static int K;
static i64 TA=0, TB=1;                 // target r = TA/TB (TB=1 for the integer case)
static std::vector<int> primes, ppw, pex;
static std::vector<int> tres;          // tres[p] = p-part of the target as a residue mod p^E
static std::vector<char> adm;
static int vpow(int x,int p){ int v=0; while(x%p==0){ x/=p; ++v; } return v; }
static int coefp(int x,int p){ int q=ppw[p], v=0, r=x; while(r%p==0){ r/=p; ++v; } i64 pe=1; for(int i=0;i<v;++i) pe*=p; return (int)(((q/pe)%q)*modinv(r,q)%q); }

// ---- candidate set (step 2).  forcedIn > 0: additionally require that forcedIn can be in S,
// i.e. only the standard filter is applied (forcing is handled by the search itself).
static std::vector<char> candidateSet(int K){
    std::vector<char> a(K+1,1); a[0]=0;
    for(bool ch=true; ch; ){
        ch=false;
        for(int p: primes){
            int q=ppw[p]; std::vector<int> ks, cs;
            for(int d=p; d<=K; d+=p) if(a[d]){ ks.push_back(d); cs.push_back(coefp(d,p)); }
            int m=ks.size(); if(!m) continue;
            int W=(q+63)/64;
            std::vector<u64> pre((size_t)(m+1)*W,0), suf((size_t)(m+1)*W,0);
            auto get=[&](const u64* b,int r){ return (b[r>>6]>>(r&63))&1; };
            auto setb=[&](u64* b,int r){ b[r>>6]|=1ULL<<(r&63); };
            setb(&pre[0],0);
            for(int i=0;i<m;++i){ u64* x=&pre[(size_t)i*W]; u64* y=&pre[(size_t)(i+1)*W]; memcpy(y,x,8*W); for(int r=0;r<q;++r) if(get(x,r)){ int t=r+cs[i]; if(t>=q) t-=q; setb(y,t); } }
            setb(&suf[(size_t)m*W],0);
            for(int i=m-1;i>=0;--i){ u64* x=&suf[(size_t)(i+1)*W]; u64* y=&suf[(size_t)i*W]; memcpy(y,x,8*W); for(int r=0;r<q;++r) if(get(x,r)){ int t=r+cs[i]; if(t>=q) t-=q; setb(y,t); } }
            for(int i=0;i<m;++i){
                int need=((tres[p]-cs[i])%q+q)%q; bool f=false; const u64* x=&pre[(size_t)i*W]; const u64* y=&suf[(size_t)(i+1)*W];
                for(int r=0;r<q && !f;++r) if(get(x,r)){ int t=need-r; if(t<0) t+=q; if(get(y,t)) f=true; }
                if(!f){ a[ks[i]]=0; ch=true; }
            }
        }
    }
    return a;
}

// ---- blocks (one per prime with candidates)
struct Blk {
    int p, E, R;
    std::vector<int> xs;     // elements in processing order: valuation descending
    std::vector<int> v;      // valuation of xs[k]
    std::vector<int> c;      // coefficient in the level-v state space (size p^v)
    std::vector<int> Rdig;   // base-p digits of R
    std::vector<int> pw;     // p^i, i=0..E
    size_t slotBase;         // offset of this block's weights in the global weight array
    size_t fwdSize;          // sum over k of p^v[k]
};
static std::vector<Blk> B;
static std::vector<std::vector<std::pair<int,int>>> slots;   // x -> (block, k)
static size_t NSLOT=0;
static i64 Dhi;
static std::vector<i64> costLo, costHi;

static void sievePrimes(){
    std::vector<char> isp(K+1,1); isp[0]=0; if(K>=1) isp[1]=0;
    for(int i=2;(i64)i*i<=K;++i) if(isp[i]) for(int j=i*i;j<=K;j+=i) isp[j]=0;
    primes.clear(); ppw.assign(K+1,0); pex.assign(K+1,0);
    for(int p=2;p<=K;++p) if(isp[p]){ primes.push_back(p); int q=1,e=0; while((i64)q*p<=K){ q*=p; ++e; } ppw[p]=q; pex[p]=e; }
}
// setupProblem: returns 0 ok; 1 = no S can exist for arithmetic reasons (a prime power of the target
// denominator exceeds K, or a prime with non-zero target residue has no usable multiples);
// 2 = the candidates sum to less than the target.
static i64 TLO, THI;                   // floor/ceil of 2^FR * target
static int setupProblem(i64 ta,i64 tb,int K_){
    { i64 g=std::__gcd(ta<0?-ta:ta,tb); if(g>1){ ta/=g; tb/=g; } }
    TA=ta; TB=tb; K=K_; sievePrimes();
    tres.assign(K+1,0);
    { i64 rem=TB;
      for(int p: primes){ int v=0; while(rem%p==0){ rem/=p; ++v; } if(v>pex[p]) return 1;
        if(v>0){ i64 q=ppw[p]; i64 pv=1; for(int i=0;i<v;++i) pv*=p; i64 bp=TB/pv; i64 inv=modinv(bp%q,q); tres[p]=(int)((i128)(TA%q)*inv%q*(q/pv)%q); } }
      if(rem!=1) return 1; }
    adm=candidateSet(K);
    costLo.assign(K+1,0); costHi.assign(K+1,0);
    for(int x=1;x<=K;++x){ costLo[x]=ONE/x; costHi[x]=(ONE+x-1)/x; }
    i128 SU=0; for(int x=1;x<=K;++x) if(adm[x]) SU+=costHi[x];
    i128 num=(i128)TA*ONE; TLO=(i64)(num/TB); THI=(i64)((num+TB-1)/TB);
    i128 D=SU-(i128)TLO; if(D<0) return 2;
    Dhi=(i64)D;
    B.clear(); NSLOT=0;
    for(int p: primes){
        Blk b; b.p=p; b.E=pex[p]; int q=ppw[p]; i64 R=0;
        std::vector<int> ms; for(int d=p;d<=K;d+=p) if(adm[d]){ ms.push_back(d); R=(R+coefp(d,p))%q; }
        if(ms.empty()){ if(tres[p]!=0) return 1; continue; }
        R=((R-tres[p])%q+q)%q;
        b.R=(int)R; b.Rdig.assign(b.E,0); { int r=b.R; for(int d=0;d<b.E;++d){ b.Rdig[d]=r%p; r/=p; } }
        b.pw.assign(b.E+1,1); for(int i=1;i<=b.E;++i) b.pw[i]=b.pw[i-1]*p;
        for(int v=b.E; v>=1; --v) for(int x: ms) if(vpow(x,p)==v){ b.xs.push_back(x); b.v.push_back(v); b.c.push_back(coefp(x,p)/b.pw[b.E-v]); }
        b.fwdSize=0; for(int v: b.v) b.fwdSize+=b.pw[v];
        b.slotBase=NSLOT; NSLOT+=b.xs.size();
        B.push_back(b);
    }
    slots.assign(K+1,{}); for(int i=0;i<(int)B.size();++i) for(int k=0;k<(int)B[i].xs.size();++k) slots[B[i].xs[k]].push_back({i,k});
    return 0;
}

struct Scratch { std::vector<i64> fwd, cur, nb, g, h; std::vector<size_t> offs; };

// Exact per-prime minimum.  lam: weights by slot (this block).  fix[x]: +1 x in E forced, -1 x not in E, 0 free.
// used[k]=1 marks an optimal set.  If pin: pin[k]/pout[k] = minimum with xs[k] forced in / out.
static i64 blockDP(const Blk& b,const i64* lam,const signed char* fix,char* used,i64* pin,i64* pout,Scratch& sc){
    const int p=b.p, E=b.E; const int M=b.xs.size();
    sc.fwd.resize(b.fwdSize);
    std::vector<i64>& cur=sc.cur; cur.assign(b.pw[E],INF); cur[0]=0; int curV=E;
    size_t off=0;
    std::vector<size_t>& offs=sc.offs; offs.resize(M);
    for(int k=0;k<M;++k){
        int v=b.v[k];
        while(curV>v){ int want=b.Rdig[E-curV]; int nS=b.pw[curV-1]; for(int s=0;s<nS;++s) cur[s]=cur[s*p+want]; cur.resize(nS); --curV; }
        int S=b.pw[v]; offs[k]=off; memcpy(&sc.fwd[off],cur.data(),sizeof(i64)*S); off+=S;
        int x=b.xs[k]; int fx=fix[x]; if(fx==-1) continue;
        i64 w=lam[k]; int cc=b.c[k]; const i64* f=&sc.fwd[offs[k]];
        i64* cu=cur.data();
        if(fx==1){ for(int s=0;s<S;++s){ int t=s+cc; if(t>=S) t-=S; cu[t]= f[s]>=INF? INF : f[s]+w; } }
        else {
            // cu[t] = min(f[t], f[t-cc]+w): two straight runs (vectorizable)
            int n1=S-cc;
            for(int s=0;s<n1;++s){ i64 val=f[s]+w; i64 o=f[s+cc]; cu[s+cc]= val<o? val:o; }
            for(int s=n1;s<S;++s){ i64 val=f[s]+w; i64 o=f[s-n1]; cu[s-n1]= val<o? val:o; }
        }
    }
    int lastV=curV;
    i64 best; { std::vector<i64>& t=sc.nb; t=cur; int V=curV; while(V>0){ int want=b.Rdig[E-V]; int nS=b.pw[V-1]; for(int s=0;s<nS;++s) t[s]=t[s*p+want]; --V; } best=t[0]; }
    if(used) memset(used,0,M);
    if(pin){ for(int k=0;k<M;++k){ pin[k]=INF; pout[k]=INF; } }
    if(best>=INF/2) return INF;
    int sEnd=0; { int mul=1; for(int d=E-lastV; d<E; ++d){ sEnd+=b.Rdig[d]*mul; mul*=p; } }
    if(used){
        int s=sEnd, V=lastV; i64 val=best;
        for(int k=M-1;k>=0;--k){
            int v=b.v[k]; while(V<v){ s=s*p+b.Rdig[E-V-1]; ++V; }
            int x=b.xs[k]; int fx=fix[x]; if(fx==-1) continue;
            const i64* f=&sc.fwd[offs[k]]; int S=b.pw[v];
            if(fx!=1 && f[s]==val) continue;                       // excluded
            used[k]=1; s-=b.c[k]; if(s<0) s+=S; val-=lam[k];
        }
    }
    if(pin){
        std::vector<i64>& g=sc.g; std::vector<i64>& h=sc.h;
        g.assign(b.pw[lastV],INF); g[sEnd]=0; int V=lastV;
        for(int k=M-1;k>=0;--k){
            int v=b.v[k];
            while(V<v){ int nS=b.pw[V+1]; h.assign(nS,INF); int d=b.Rdig[E-V-1]; for(int s=0;s<b.pw[V];++s) if(g[s]<INF) h[s*p+d]=g[s]; g.swap(h); ++V; }
            int x=b.xs[k]; int cc=b.c[k]; int S=b.pw[v]; i64 w=lam[k]; int fx=fix[x];
            const i64* f=&sc.fwd[offs[k]];
            i64 bin=INF, bout=INF;
            const i64* gp=g.data();
            if(fx!=-1){ int n1=S-cc; i64 m1=INF; for(int s=0;s<n1;++s){ i64 val=f[s]+gp[s+cc]; if(val<m1) m1=val; } for(int s=n1;s<S;++s){ i64 val=f[s]+gp[s-n1]; if(val<m1) m1=val; } if(m1<INF/2) bin=m1+w; }
            if(fx!=1){ i64 m1=INF; for(int s=0;s<S;++s){ i64 val=f[s]+gp[s]; if(val<m1) m1=val; } if(m1<INF/2) bout=m1; }
            pin[k]=bin; pout[k]=bout;
            h.resize(S); i64* hp=h.data();
            if(fx==-1){ for(int s=0;s<S;++s) hp[s]=gp[s]; }
            else if(fx==1){ int n1=S-cc; for(int s=0;s<n1;++s) hp[s]= gp[s+cc]>=INF? INF: gp[s+cc]+w; for(int s=n1;s<S;++s) hp[s]= gp[s-n1]>=INF? INF: gp[s-n1]+w; }
            else { int n1=S-cc; for(int s=0;s<n1;++s){ i64 a=gp[s], bb=gp[s+cc]+w; hp[s]= a<bb? a:bb; } for(int s=n1;s<S;++s){ i64 a=gp[s], bb=gp[s-n1]+w; hp[s]= a<bb? a:bb; } }
            g.swap(h);
        }
    }
    return best;
}

// exact check of a set S: res_p(S) == tres[p] for every prime p <= K, and a fixed-point enclosure of the
// sum inside (r-1, r+1).  The residue conditions make sum - r an integer, so the two together give sum = r.
static bool exactCheck(const std::vector<int>& S,std::string& why){
    std::vector<char> in(K+1,0);
    for(int x: S){ if(x<1||x>K||in[x]){ why="not distinct / out of range"; return false; } in[x]=1; }
    for(int p: primes){ i64 r=0; int q=ppw[p]; for(int x=p;x<=K;x+=p) if(in[x]) r=(r+coefp(x,p))%q; if(r!=tres[p]){ why="residue mod "+std::to_string(q)+" wrong"; return false; } }
    i128 lo=0, hi=0; for(int x: S){ lo+=ONE/x; hi+=(ONE+x-1)/x; }
    if(!((i128)THI-ONE < lo && hi < (i128)TLO+ONE)){ why="value not in (r-1,r+1)"; return false; }
    why="ok"; return true;
}
static std::chrono::steady_clock::time_point T0c=std::chrono::steady_clock::now();
static long long msNow(){ return std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-T0c).count(); }
