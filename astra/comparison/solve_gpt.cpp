// g++ -std=c++26 -O3 -march=native solve_gpt.cpp -o solve
// Requires a compiler with signed 128-bit integer support.
// ./solve > subsets.txt              (statistics go to standard error)
// ./solve 79 > alternative.txt       (optional different core)
// All bounds are one-sided integer inequalities. No approximate equality test.
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Z = int64_t;
using Wide = __int128_t;
constexpr int L = 48;
constexpr Z U = 10000000000000000LL;
constexpr int N = 22, M = 83, C = 96;
constexpr int K = 3, J = 9;
constexpr Z price[J] = {65000000000000,54000000000000,76000000000000,
                        45000000000000,35000000000000,25000000000000,
                        17000000000000,10000000000000,87000000000000};
int n, stop; // prime[n] is the first non-core prime, prime[stop] = 503
vector<int> prime;
int inv[C][C], remnant[C];
Z terms[L];
Z coreNodes, tailNodes, partitions, directNodes, maxBound;
set<vector<Z>> answers;
void check(bool b) {
    if (!b) throw runtime_error("search or arithmetic guard failed");
}
Z upper(Z d) { return U/d + 1; }
bool isPrime(Z p) {
    if (p < 2 || p%2 == 0) return p == 2;
    for (Z d = 3; d <= p/d; d += 2) if (p%d == 0) return false;
    return true;
}
int inverse(int a, int m) {
    int b=m;
    Z u=1, v=0;
    while (b) {
        int q=a/b;
        a-=q*b; swap(a,b);
        u-=q*v; swap(u,v);
    }
    check(a==1);
    return int((u%m+m)%m);
}

// Independent exact test. D is the LCM of all the denominators so far.
void report(int count) {
    vector<Z> a(terms,terms+count);
    sort(a.begin(),a.end());
    check(adjacent_find(a.begin(),a.end())==a.end());
    Wide D=1;
    for (Z x : a) {
        Z y=x/gcd(x,Z(D%x));
        check(D<=numeric_limits<Wide>::max()/y);
        D*=y;
    }
    check(D<=numeric_limits<Wide>::max()/L);
    Wide numerator=0;
    for (Z x : a) numerator+=D/x;
    if (numerator==D) check(answers.insert(a).second);
}

// A demand r at p means the remaining neighbors must sum to r in F_p
// when each neighbor q is replaced by its multiplicative inverse.
struct Demand { int p,r; };

// With no spare terms, partition the nonzero demands into stars.
// In a block the common larger prime is determined by a fractional part.
struct Stars {
    const vector<Demand>& v;
    int low;
    Wide D=1, frac[L], weight[L];
    Z seen[L];
    Stars(const vector<Demand>& demands,int minimum):v(demands),low(minimum) {}
    void run(int count) {
        ++partitions;
        check(v.size()<30);
        for (auto x:v) {
            check(D<=numeric_limits<Wide>::max()/64/x.p);
            D*=x.p;
        }
        for (size_t i=0;i<v.size();++i) {
            weight[i]=D/v[i].p;
            frac[i]=weight[i]*v[i].r;
        }
        split((1u<<v.size())-1,count,0);
    }
    void split(unsigned mask,int count,int depth) {
        if (!mask) { report(count); return; }
        if (!(mask&(mask-1))) return; // no singleton star
        int i=int(std::bit_width(mask))-1;
        extend(mask,mask^(1u<<i),1u<<i,frac[i],weight[i],count,depth);
    }
    void extend(unsigned mask,unsigned options,unsigned block,Wide f,Wide s,
                int count,int depth) {
        // f/D = fractional part of sum r_p/p, s/D = sum 1/p.
        if (f && s>=f && s/f>=low && s%f==0) {
            Wide q=s/f;
            bool good=true;
            for (unsigned a=block;a;a&=a-1) {
                auto x=v[std::countr_zero(a)];
                if ((q%x.p)*x.r%x.p!=1) { good=false; break; }
            }
            for (int a=0;a<depth;++a) if (seen[a]==q) good=false;
            if (good) {
                check(q<=numeric_limits<Z>::max()/v.back().p);
                if (isPrime(Z(q))) {
                    int m=count;
                    for (unsigned a=block;a;a&=a-1) {
                        Wide x=q*v[std::countr_zero(a)].p;
                        check(x<=numeric_limits<Z>::max());
                        terms[m++]=Z(x);
                    }
                    seen[depth]=Z(q);
                    split(mask^block,m,depth+1);
                }
            }
        }
        while (options) {
            int i=std::countr_zero(options);
            options&=options-1;
            Wide t=f+frac[i];
            if (t>=D) t-=D;
            extend(mask,options,block|(1u<<i),t,s+weight[i],count,depth);
        }
    }
};

// Direct search beyond the DP tables. "need" is U minus the sum of
// upper(d) for selected terms. It underestimates the true deficit by <=48.
void direct(const vector<Demand>& v,int low,int count,Z need) {
    int h=L-count-int(v.size());
    if (h<0 || need < -L) return;
    if (v.empty()) { if (need<=0) report(count); return; }
    if (!h) { Stars(v,prime[low]).run(count); return; }
    check(need>0);
    Z s=h*(U/2);
    for (auto x:v) s+=upper(x.p);
    Z last=s/need;
    if (last<prime[low]) return;
    ++directNodes;
    maxBound=max(maxBound,last);
    check(last<prime.back()); // never truncate the mathematically derived bound
    for (int a=low;prime[a]<=last;++a) {
        int q=prime[a];
        vector<Demand> list=v;
        if (h>=2) {
            // A presently satisfied smaller vertex requires at least two
            // additional edges if used. Include even skipped primes.
            for (int j=0;j<a;++j) {
                bool active=false;
                for (auto x:v) if (x.p==prime[j]) active=true;
                if (!active) list.push_back({prime[j],0});
            }
        }
        // Choose a nonempty set of smaller neighbors of q. Each use
        // spends one term and changes the number of nonzero demands.
        auto visit=[&](auto&& self,int start,int m,Z delta,int spare,int r)->void {
            if (delta < -L) return;
            if (m!=count && spare>=(r!=0)) {
                vector<Demand> next;
                for (auto x:list) if (x.r) next.push_back(x);
                if (r) next.push_back({q,r});
                direct(next,a+1,m,delta);
            }
            if (m==L) return;
            for (int i=start;i<int(list.size());++i) {
                auto [x,u]=list[i];
                if (!u && spare<2) break; // zero demands were appended last
                bool done=Z(q)*u%x==1;
                int cost=done?0:(u?1:2);
                if (cost>spare) continue;
                list[i].r=(u+x-inverse(q,x))%x;
                terms[m]=Z(x)*q;
                self(self,i+1,m+1,delta-upper(terms[m]),spare-cost,
                     (r+q-inverse(x,q))%q);
                list[i].r=u;
            }
        };
        visit(visit,0,count,need,h,0);
    }
}

// suffix[j][i][a][r] bounds the best score for a demand r at prime[i]
// using neighbors from prime[j] onward, with score upper(p*q)-price[a].
vector<Z> suffix[C][C][J];
void prepare(int threshold) {
    constexpr int limit=1000000;
    vector<bool> composite(limit+1);
    for (int x=2;x<=limit;++x) if (!composite[x]) {
        prime.push_back(x);
        if (x<=limit/x)
            for (int y=x*x;y<=limit;y+=x) composite[y]=true;
    }
    n=int(lower_bound(prime.begin(),prime.end(),threshold)-prime.begin());
    stop=int(lower_bound(prime.begin(),prime.end(),503)-prime.begin());
    check(n<=N && stop<C && prime[n-1]<M);
    for (int i=0;i<stop;++i) for (int j=0;j<stop;++j)
        if (i!=j) inv[i][j]=inverse(prime[j],prime[i]);
    for (int i=0;i<stop;++i) for (int a=0;a<J;++a) {
        int x=prime[i];
        check(price[a]>upper(2*503) && price[a]>upper(threshold*threshold));
        // Any nonempty choice beyond the table costs at least one edge.
        auto& end=suffix[stop][i][a];
        end.assign(x,upper(x*503)-price[a]);
        end[0]=0;
        for (int j=stop-1;j>i;--j) {
            auto& z=suffix[j][i][a];
            auto& y=suffix[j+1][i][a];
            z.resize(x);
            for (int r=0;r<x;++r)
                z[r]=max(y[r],y[(r+x-inv[i][j])%x]+upper(x*prime[j])-price[a]);
        }
    }
}

void tail(int j,int count,int k,Z need);
// Process non-core primes in increasing order, including all possibilities
// for a prime with no smaller neighbors. Its later edges are still possible.
void tailRow(int j,int i,int count,int k,Z need,int a,Z slack,int r) {
    if (slack<0 || count+k>L || need < -L) return;
    if (i<0) {
        remnant[j]=r;
        tail(j+1,count,k+(r!=0),need);
        return;
    }
    int u=remnant[i], x=prime[i], q=prime[j], v=(u+x-inv[i][j])%x;
    Z t=upper(x*q);
    Z b=slack-suffix[j][i][a][u];
    tailRow(j,i-1,count,k,need,a,b+suffix[j+1][i][a][u],r);
    int newK=k+(v!=0)-(u!=0);
    if (count+1+newK<=L) {
        terms[count]=x*q;
        remnant[i]=v;
        tailRow(j,i-1,count+1,newK,need-t,a,b+suffix[j+1][i][a][v]+t-price[a],
                (r+q-inv[j][i])%q);
        remnant[i]=u;
    }
}
void tail(int j,int count,int k,Z need) {
    if (count+k>L || need < -L) return;
    if (!k) {
        // The current sum is integral. A nonempty completion is <1.
        if (need<=0) report(count);
        return;
    }
    ++tailNodes;
    if (count+k==L || j==stop) {
        vector<Demand> v;
        for (int i=0;i<j;++i) if (remnant[i]) v.push_back({prime[i],remnant[i]});
        check(int(v.size())==k);
        direct(v,j,count,need);
        return;
    }
    Z best=numeric_limits<Z>::max();
    int pick=0;
    for (int a=0;a<J;++a) {
        Z b=price[a]*(L-count)-need;
        for (int i=0;i<j;++i) b+=suffix[j][i][a][remnant[i]];
        if (b<0) return;
        if (b<best) { pick=a; best=b; }
    }
    tailRow(j,j-1,count,k,need,pick,best,0);
}

// Core branch-and-bound. Split every undetermined internal edge score
// between the two ends, then allow the ends to make independent choices.
// Each vertex can be optimized by a small modular subset DP.
int sub[N][N][M];
Z value[N][N];
struct Bound {
    Z f[N][N+1][M], w[N][N];
    void build(int b,int a) {
        // b is the number of still-undecided core vertices.
        Z g[N+1][M];
        for (int i=0;i<b;++i) {
            for (int j=0;j<i;++j) {
                Z total=value[i][j]-price[a];
                w[i][j]=total/2;
                w[j][i]=total-w[i][j];
            }
            auto& z=suffix[n][i][a];
            copy(z.begin(),z.end(),f[i][0]);
        }
        // Balancing is only a speed heuristic. Even zero passes are valid.
        constexpr int passes=15;
        for (int pass=0;pass<=passes;++pass) for (int i=0;i<b;++i) {
            int m=prime[i];
            if (pass<passes) {
                for (int r=0;r<m;++r) g[b][r]=r?-U*20:0;
                for (int j=b-1;j>=0;--j) for (int r=0;r<m;++r)
                    g[j][r]=max(g[j+1][r],g[j+1][sub[i][j][r]]+w[i][j]);
            }
            for (int j=0;j<b;++j) {
                if (j!=i && pass<passes) {
                    // Move some score to the other endpoint without
                    // changing the total. Estimate the advantage of ij.
                    Z yes=-U*30,no=yes;
                    for (int r=0;r<m;++r) {
                        yes=max(yes,f[i][j][r]+g[j+1][(2*m-r-inv[i][j])%m]+w[i][j]);
                        no=max(no,f[i][j][r]+g[j+1][(m-r)%m]);
                    }
                    Z shift=(yes-no)/2;
                    if (abs(w[i][j]-shift)<=U && abs(w[j][i]+shift)<=U) {
                        w[i][j]-=shift;
                        w[j][i]+=shift;
                    }
                }
                for (int r=0;r<m;++r)
                    f[i][j+1][r]=max(f[i][j][r],f[i][j][sub[i][j][r]]+w[i][j]);
            }
        }
        for (int i=0;i<b;++i) for (int j=0;j<i;++j)
            check(w[i][j]+w[j][i]==value[i][j]-price[a]);
    }
};
Bound bounds[N][K];
int pending[N]; // demand from the rows already processed
Z frozen[N][K]; // bound for external edges at those rows
void core(int i,Z need,int k,int count);

// Decide the edges from i to j-1,...,0, keeping an upper bound on the
// score at the other endpoints. slack excludes i's remaining local score.
void coreRow(const Bound& b,int i,int j,int r,Z slack,int k,int count,Z need) {
    if (slack+b.f[i][j][r]<0 || count+k>L) return;
    if (!j) {
        remnant[i]=r;
        if (i) for (int a=0;a<K;++a)
            frozen[i-1][a]=frozen[i][a]+bounds[i][a].f[i][0][r];
        core(i-1,need,k+(r!=0),count);
        return;
    }
    --j;
    int v=pending[j], u=sub[j][i][v];
    Z no=b.f[j][i][v], yes=b.f[j][i][u]+b.w[j][i];
    Z rest=slack-max(no,yes);
    coreRow(b,i,j,r,rest+no,k,count,need);
    if (count+k==L) return;
    pending[j]=u;
    terms[count]=prime[i]*prime[j];
    coreRow(b,i,j,sub[i][j][r],rest+yes+b.w[i][j],k,count+1,need-value[i][j]);
    pending[j]=v;
}
void core(int i,Z need,int k,int count) {
    if (count+k>L || need < -L) return;
    if (i<0) { tail(n,count,k,need); return; }
    ++coreNodes;
    Z best=numeric_limits<Z>::max();
    int pick=0;
    for (int a=0;a<K;++a) {
        auto& b=bounds[i][a];
        Z u=price[a]*(L-count)-need+frozen[i][a];
        for (int j=0;j<=i;++j) u+=b.f[j][i+1][pending[j]];
        if (u<0) return;
        if (u<best) { pick=a; best=u; }
    }
    auto& b=bounds[i][pick];
    coreRow(b,i,i,pending[i],best-b.f[i][i+1][pending[i]],k,count,need);
}

void printLocalTime(const char* label, chrono::system_clock::time_point time) {
    const auto stamp=chrono::system_clock::to_time_t(time);
    cerr<<label;
    if (const auto* local=std::localtime(&stamp))
        cerr<<std::put_time(local,"%Y-%m-%d %H:%M:%S");
    else
        cerr<<"unavailable";
    cerr<<'\n';
}

int main(int argc,char** argv) {
    int threshold=argc==1?83:stoi(argv[1]);
    check(threshold==83 || threshold==79);
    printLocalTime("Start time: ",chrono::system_clock::now());
    const auto start=chrono::steady_clock::now();
    prepare(threshold);
    for (int i=0;i<n;++i) for (int j=0;j<n;++j) {
        value[i][j]=upper(prime[i]*prime[j]);
        for (int r=0;r<prime[i];++r)
            sub[i][j][r]=(r+prime[i]-inv[i][j])%prime[i];
    }
    for (int i=0;i<n;++i) for (int a=0;a<K;++a) bounds[i][a].build(i+1,a);
    core(n-1,U,0,0);
    const chrono::duration<double> elapsed=chrono::steady_clock::now()-start;
    printLocalTime("End time:   ",chrono::system_clock::now());
    cerr<<"Elapsed time: "<<fixed<<setprecision(3)<<elapsed.count()<<" s\n";
    cerr<<"Core nodes "<<coreNodes<<", tail nodes "<<tailNodes
        <<", direct nodes "<<directNodes<<", largest direct upper bound "<<maxBound
        <<", star calls "<<partitions<<'\n';
    for (int m=0;m<=L;++m) {
        int count=0;
        for (const auto& x:answers) if (int(x.size())==m) {
            ++count;
            for (int i=0;i<m;++i) cout<<x[i]<<(i+1==m?'\n':' ');
        }
        if (count) cerr<<m<<" terms: "<<count<<'\n';
    }
    cerr<<"Total: "<<answers.size()<<'\n';
}
