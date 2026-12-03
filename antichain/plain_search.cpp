// plain_search.cpp -- constructive search for antichain representations 1 = sum_{n in T} 1/n with |T| = K.
// Exact integer arithmetic only (unsigned __int128); no floating point.
//
// T = C u F, where
//   C ("core")   : K-J squarefree semiprimes p*q with p < q <= B whose reciprocal sum lies in [1 - 1/W, 1);
//   F ("fixers") : at most J squarefree integers with >= 3 prime factors, all dividing D, where r = 1 - sum(C) = a/D in lowest
//                  terms; the prime set of each fixer is independent in the graph of C (so no element of C divides it),
//                  and no fixer divides another.
// Writing c = D/n for a fixer n, the fixers are exactly sets of divisors c of D with  sum c = a,  which is searched
// exhaustively in decreasing order of c (the largest c is >= a/J).  Every set printed has reciprocal sum exactly 1.
//
//   g++ -O2 -pthread -o plain_search plain_search.cpp
//   ./plain_search 61 43 4 600 4        # B=61, K=43, J=4, W=600, 4 threads : prints twelve 43-element solutions
//   usage: ./plain_search B K J W [threads] [work cap per core] [exponent e: fixers <= 10^e, default 30] [max core element]
//   environment: SLICE=i/n, IDS=file, NEWP=p0, CAPLOG=file, COUNTONLY=1, VERBOSE=1 (see main);
//                MITM=k / HYBRID=w : exact meet-in-the-middle fixer solver without work cap (Solver::solveMITM; NOTES 9.2)
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;
typedef unsigned __int128 u128;
static vector<int> PR; static int NP;
static vector<int> itemP, itemQ, itemN; static vector<u128> val; static u128 D0;
static int NI, M, J; static u128 WIN; static vector<vector<u128>> best; static u128 NMAX;
static string s128(u128 x){ if(x==0) return "0"; string s; while(x){ s+=char('0'+(int)(x%10)); x/=10;} reverse(s.begin(),s.end()); return s; }
static u128 gcd128(u128 a,u128 b){ while(b){ u128 t=a%b; a=b; b=t;} return a; }
struct Core { bitset<512> in; u128 N; };
static vector<Core> cores; static bitset<512> curin;
static void dfs(int pos,int cnt,u128 N){
  if(cnt==M){ if(N>=D0-WIN && N<D0){ cores.push_back({curin,N}); } return; }
  if(pos==NI) return; int need=M-cnt; if(NI-pos<need) return;
  if(N+best[pos][need] < D0-WIN) return;
  u128 N2=N+val[pos]; if(N2<D0){ curin[pos]=1; dfs(pos+1,cnt+1,N2); curin[pos]=0; }
  dfs(pos+1,cnt,N);
}
struct Solver {
  vector<int> up; vector<unsigned> adj; int u; u128 D; bool odd; 
  vector<u128> cs; vector<unsigned> ms; // valid fixers: c = D/n ascending, mask
  vector<int> chosen; vector<vector<int>> out; long long work=0; long long cap;
  void gen(int idx,u128 prod,unsigned mask,unsigned forb,int cnt,vector<pair<u128,unsigned>>&res){
    if(idx<0){ if(cnt>=3) res.push_back({prod,mask}); return; }
    gen(idx-1,prod,mask,forb,cnt,res);
    if(!(forb>>idx&1)){ u128 np=prod*(u128)up[idx]; if(np<=NMAX) gen(idx-1,np,mask|(1u<<idx),forb|adj[idx],cnt+1,res); }
  }
  void build(){ vector<pair<u128,unsigned>> r; gen(u-1,1,0,0,0,r); sort(r.begin(),r.end(),[](const pair<u128,unsigned>&a,const pair<u128,unsigned>&b){return a.first>b.first;});
    for(auto&x:r){ cs.push_back(D/x.first); ms.push_back(x.second);} }
  int lb(u128 x,int hi){ return lower_bound(cs.begin(),cs.begin()+hi,x)-cs.begin(); } // first idx with c>=x
  bool nested(int i){ for(int j:chosen){ unsigned a=ms[i],b=ms[j]; if((a&b)==a||(a&b)==b) return true; } return false; }
  void solve(u128 rem,int left,int hiIdx){ // sum of <=left c's with index < hiIdx equals rem
    if(work>cap) return;
    if(odd && ((rem&1)!=(u128)(left&1))) left--;
    if(left<=0) return;
    int top=lb(rem,hiIdx); // indices < top have c < rem
    if(top<hiIdx && cs[top]==rem){ if(!nested(top)){ chosen.push_back(top); out.push_back(chosen); chosen.pop_back(); } }
    if(left==1) return;
    u128 clo=(rem+left-1)/left; int lo=lb(clo,top);
    if(left==2 || (odd && left==3)){ // exactly two terms (if odd && left==3 then rem is odd... handled: left parity matched => 3 terms allowed)
    }
    if(left==2){ for(int i=top-1;i>=lo;i--){ work++; u128 c2=rem-cs[i]; int k=lb(c2,i); if(k<i && cs[k]==c2){ if(!nested(i)){ chosen.push_back(i); if(!nested(k)){ chosen.push_back(k); out.push_back(chosen); chosen.pop_back(); } chosen.pop_back(); } } } return; }
    for(int i=top-1;i>=lo;i--){ work++; if(nested(i)) continue; chosen.push_back(i); solve(rem-cs[i],left-1,i); chosen.pop_back(); if(work>cap) return; }
  }
  // ---------------------------------------------------------------------------------------------------------------------
  // Exact meet-in-the-middle solver for "heavy" cores (MITM=1), no work cap.  It finds all solutions with exactly Lt terms
  // c_{i_1} > ... > c_{i_Lt} (3 <= Lt <= 5; indices ascend with c).  Top part: i_1 > ... > i_{Lt-2}; bottom pair k > l,
  // k < i_{Lt-2}.  With r_m = rem - c_{i_1} - ... - c_{i_{m-1}}, the m-th top term is the largest of the Lt-m+1 remaining
  // terms, hence  c_{i_m} < r_m  and  (Lt-m+1) c_{i_m} >= r_m.  The bottom pair satisfies c_k + c_l = s := rem - (top sum).
  // Both sides are joined on the residue of their sum modulo the prime MH (MH does not divide D): for every t in [0,MH)
  // the top parts with sum = t (mod MH) are put into a hash table keyed by s, and all pairs k > l with
  // c_k + c_l = rem - t (mod MH) and smin <= c_k + c_l <= smax (the range of the keys of that table) are streamed through
  // it.  Every hit is verified exactly: 128-bit key, i_{Lt-2} > k, pairwise non-nested.  Nothing is pruned by "nested"
  // before the final check, so the set of solutions is the same as that of solve().
  static const int MH=1009;
  struct TopE { u128 s; int ix[3]; };
  struct Pre { u128 r; int lo, top, rs; int ix[2]; };
  long long mitmTops=0, mitmPairs=0, mitmPres=0;
  void solveMITM(u128 rem,int Lt,int nth){
    int n=cs.size(); if(Lt<3||Lt>5||n<Lt) return;
    if(odd && ((rem&1)!=(u128)(Lt&1))) return;
    vector<int> res(n); vector<vector<int>> RL(MH); vector<vector<u128>> RC(MH);
    for(int i=0;i<n;i++){ res[i]=(int)(cs[i]%(u128)MH); RL[res[i]].push_back(i); RC[res[i]].push_back(cs[i]); }
    int remr=(int)(rem%(u128)MH);
    // prefixes: the first Lt-3 top terms (one empty prefix for Lt=3)
    vector<Pre> pres; { int pre[2];
      function<void(int,u128,int,int)> rec=[&](int m,u128 r,int hi,int rs){
        int top=lb(r,hi); u128 clo=(r+(u128)(Lt-m))/(u128)(Lt-m+1); int lo=lb(clo,top);
        if(m==Lt-2){ if(lo<top){ Pre p; p.r=r; p.lo=lo; p.top=top; p.rs=rs; p.ix[0]=m>1?pre[0]:-1; p.ix[1]=m>2?pre[1]:-1; pres.push_back(p); } return; }
        for(int i=top-1;i>=lo;i--){ pre[m-1]=i; rec(m+1,r-cs[i],i,(rs+res[i])%MH); } };
      rec(1,rem,n,0); }
    mitmPres+=pres.size();
    atomic<int> tk(0); atomic<long long> ntops(0), npairs(0); mutex omx;
    auto worker=[&](){ vector<TopE> tops; vector<int> tab; vector<unsigned> tag;
      while(true){ int t=tk++; if(t>=MH) break;
        tops.clear();
        for(const Pre&p:pres){ int need=(t-p.rs)%MH; if(need<0) need+=MH; const vector<int>&v=RL[need];
          auto it=lower_bound(v.begin(),v.end(),p.lo);
          for(;it!=v.end()&&*it<p.top;++it){ TopE e; e.s=p.r-cs[*it]; int q=0; if(Lt>=4) e.ix[q++]=p.ix[0]; if(Lt>=5) e.ix[q++]=p.ix[1]; e.ix[q++]=*it; for(;q<3;q++) e.ix[q]=-1; tops.push_back(e); } }
        if(tops.empty()) continue;
        ntops+=tops.size();
        u128 smin=tops[0].s, smax=tops[0].s; for(const TopE&e:tops){ if(e.s<smin) smin=e.s; if(e.s>smax) smax=e.s; }
        size_t sz=16; while(sz<2*tops.size()) sz<<=1; size_t mask=sz-1; tab.assign(sz,-1); tag.assign(sz,0);
        auto hsh=[&](u128 s)->unsigned long long{ unsigned long long x=(unsigned long long)s ^ ((unsigned long long)(s>>64)*0xD6E8FEB86659FD93ULL); x*=0x9E3779B97F4A7C15ULL; return x^(x>>29); };
        for(size_t j=0;j<tops.size();j++){ unsigned long long h=hsh(tops[j].s); size_t q=h&mask; while(tab[q]>=0) q=(q+1)&mask; tab[q]=(int)j; tag[q]=(unsigned)(h>>32); }
        int tb=(remr-t)%MH; if(tb<0) tb+=MH;
        int klo=lb(smin/2+1,n), khi=lb(smax,n);       // 2 c_k > s >= smin  and  c_k < s <= smax
        long long cnt=0;
        for(int k=klo;k<khi;k++){ u128 ck=cs[k]; int need=(tb-res[k])%MH; if(need<0) need+=MH; const vector<int>&v=RL[need]; const vector<u128>&vc=RC[need];
          u128 lmin = smin>ck ? smin-ck : 0; u128 lmax = smax-ck;
          size_t j=lower_bound(vc.begin(),vc.end(),lmin)-vc.begin();
          for(;j<v.size()&&v[j]<k;j++){ if(vc[j]>lmax) break; u128 s=ck+vc[j]; cnt++;
            unsigned long long h=hsh(s); size_t q=h&mask; unsigned tg=(unsigned)(h>>32);
            while(tab[q]>=0){ if(tag[q]==tg && tops[tab[q]].s==s){ const TopE&e=tops[tab[q]]; int l=v[j];
                if(e.ix[Lt-3]>k){ int a[5]; int na=0; for(int z=0;z<Lt-2;z++) a[na++]=e.ix[z]; a[na++]=k; a[na++]=l; bool ok=true;
                  for(int x=0;x<na&&ok;x++) for(int y=x+1;y<na&&ok;y++){ unsigned A=ms[a[x]],Bm=ms[a[y]]; if((A&Bm)==A||(A&Bm)==Bm) ok=false; }
                  if(ok){ lock_guard<mutex> lk(omx); out.push_back(vector<int>(a,a+na)); } } }
              q=(q+1)&mask; } } }
        npairs+=cnt; } };
    vector<thread> th; for(int t=0;t<nth;t++) th.emplace_back(worker); for(auto&x:th) x.join();
    mitmTops+=ntops; mitmPairs+=npairs;
  }
};
int main(int argc,char**argv){
  int B=atoi(argv[1]); int K=atoi(argv[2]); J=atoi(argv[3]); long long W=atoll(argv[4]); int nth=argc>5?atoi(argv[5]):4; long long cap=argc>6?atoll(argv[6]):2000000000LL; 
  int maxitem=argc>8?atoi(argv[8]):1000000;
  NMAX=1; { // NMAX = 10^k from arg (integer power of ten exponent)
    int e=argc>7?atoi(argv[7]):30; for(int i=0;i<e;i++) NMAX*=10; }
  for(int i=2;i<=B;i++){bool ok=true;for(int j=2;j*j<=i;j++)if(i%j==0)ok=false; if(ok)PR.push_back(i);} NP=PR.size();
  D0=1; for(int p:PR) D0*=(u128)p;
  vector<array<int,3>> its; for(int i=NP-1;i>=1;i--) for(int j=0;j<i;j++) if(PR[i]*PR[j]<=maxitem) its.push_back({i,j,PR[i]*PR[j]});
  sort(its.begin(),its.end(),[](const array<int,3>&a,const array<int,3>&b){return a[2]<b[2];});
  for(auto&t:its){ itemP.push_back(t[0]); itemQ.push_back(t[1]); itemN.push_back(t[2]); val.push_back(D0/(u128)t[2]); }
  NI=its.size(); M=K-J; WIN=D0/(u128)W;
  best.assign(NI+1, vector<u128>(M+2,0));
  for(int pos=NI-1;pos>=0;pos--) for(int t=1;t<=M+1;t++) best[pos][t]= (pos+t<=NI)? best[pos+1][t-1]+val[pos] : 0;
  dfs(0,0,0);
  fprintf(stderr,"B=%d NI=%d K=%d J=%d M=%d window=1/%lld cores=%zu\n",B,NI,K,J,M,W,cores.size());
  // NEWP=p0 : keep only the cores that contain an element with a prime factor > p0 (to extend a finished run with bound p0 to a larger B)
  if(getenv("NEWP")){ int p0=atoi(getenv("NEWP")); vector<Core> kept; for(auto&c:cores){ bool ok=false; for(int i=0;i<NI&&!ok;i++) if(c.in[i] && PR[itemP[i]]>p0) ok=true; if(ok) kept.push_back(c); }
    cores.swap(kept); fprintf(stderr,"NEWP=%d: %zu cores with a prime > %d\n",p0,cores.size(),p0); }
  if(getenv("COUNTONLY")) return 0;
  // SLICE=i/n : only the cores with index = i (mod n) are solved (chunked, resumable runs; the union over i = 0..n-1 is the full run)
  // IDS=file : only the cores whose indices are listed in the file are solved (used to re-solve capped cores with a larger cap);
  // CAPLOG=file : the indices of the cores that hit the work cap are appended to this file
  vector<char> only; if(getenv("IDS")){ only.assign(cores.size(),0); ifstream f(getenv("IDS")); size_t x; while(f>>x) if(x<cores.size()) only[x]=1; }
  bool verbose = getenv("VERBOSE")!=nullptr; // VERBOSE=1 : one progress line per core
  // MITM=k : solve every selected core with the exact meet-in-the-middle solver (k inner threads per core, no work cap);
  //          used for the cores that hit the work cap:  MITM=4 IDS=file ./plain_search B K J W 1
  int mitm = getenv("MITM") ? atoi(getenv("MITM")) : 0;
  // HYBRID=w : standard solver with work cap w; a core that exceeds it is solved again from scratch by the exact
  //            meet-in-the-middle solver, so that no core is left capped
  long long hybrid = getenv("HYBRID") ? atoll(getenv("HYBRID")) : 0; atomic<long long> nhyb(0);
  FILE* caplog = getenv("CAPLOG") ? fopen(getenv("CAPLOG"),"a") : nullptr;
  size_t sliceI=0, sliceN=1; if(getenv("SLICE")){ unsigned long a=0,b=1; if(sscanf(getenv("SLICE"),"%lu/%lu",&a,&b)==2 && b>0 && a<b){ sliceI=a; sliceN=b; } else { fprintf(stderr,"bad SLICE\n"); return 1; } }
  atomic<size_t> ticket(0); atomic<long long> sols(0), capped(0); mutex mx; vector<thread> th;
  for(int t=0;t<nth;t++) th.emplace_back([&](){ while(true){ size_t id=ticket++; if(id>=cores.size()) break; if(id%sliceN!=sliceI) continue; if(!only.empty() && !only[id]) continue; Core&c=cores[id];
      u128 R=D0-c.N; u128 g=gcd128(R,D0); Solver S; S.D=D0/g; u128 a=R/g; S.cap=cap;
      for(int i=0;i<NP;i++) if(S.D%(u128)PR[i]==0) S.up.push_back(PR[i]); S.u=S.up.size(); S.adj.assign(S.u,0); S.odd=(S.D&1);
      map<int,int> idx; for(int i=0;i<S.u;i++) idx[S.up[i]]=i;
      for(int i=0;i<NI;i++) if(c.in[i]){ auto x=idx.find(PR[itemP[i]]); auto y=idx.find(PR[itemQ[i]]); if(x!=idx.end()&&y!=idx.end()){ S.adj[x->second]|=1u<<y->second; S.adj[y->second]|=1u<<x->second; } }
      S.build();
      auto exact=[&](int inner){ for(int Lt=J;Lt>=3;Lt--) S.solveMITM(a,Lt,inner); S.cap=LLONG_MAX; S.solve(a,min(J,2),(int)S.cs.size()); };  // exact, no cap
      if(mitm>0) exact(mitm);
      else { if(hybrid>0) S.cap=hybrid; S.solve(a,J,(int)S.cs.size());
        if(hybrid>0 && S.work>S.cap){ S.out.clear(); S.chosen.clear(); S.work=0; exact(1); nhyb++; } }
      if(S.work>cap){ capped++; if(caplog){ lock_guard<mutex> lk(mx); fprintf(caplog,"%zu\n",id); fflush(caplog); } }
      if(!S.out.empty()){ lock_guard<mutex> lk(mx); for(auto&v:S.out){ sols++; printf("SOLUTION size=%d :",(int)(M+v.size())); for(int i=0;i<NI;i++) if(c.in[i]) printf(" %d",itemN[i]); printf(" |"); for(int x:v) printf(" %s",s128(S.D/S.cs[x]).c_str()); printf("\n"); } fflush(stdout); }
      if(id%200==0 || verbose){ fprintf(stderr,"  core %zu/%zu sols=%lld capped=%lld (u=%d fixers=%zu work=%lld mitm: prefixes=%lld tops=%lld pairs=%lld)\n",id,cores.size(),(long long)sols,(long long)capped,S.u,S.cs.size(),S.work,S.mitmPres,S.mitmTops,S.mitmPairs); }
  }});
  for(auto&x:th) x.join();
  if(hybrid>0) fprintf(stderr,"hybrid: %lld cores solved by the meet-in-the-middle solver\n",(long long)nhyb);
  fprintf(stderr,"done cores=%zu sols=%lld capped=%lld\n",cores.size(),(long long)sols,(long long)capped);
}
