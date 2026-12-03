// padic_search.cpp -- exact prime-by-prime (p-adic) search for antichain Egyptian fractions.
//
// Finds ALL sets  T = M u R  with
//     M  an antichain (divisibility) of K-J integers in [2, L] having >= 2 distinct prime factors,
//     R  = {} (J = 0)  or  R = {n}, n > L  (J = 1),
//     sum_{t in T} 1/t = a/b   (default a/b = 1),   and no element of M dividing n.
//
// Integer arithmetic only (no floating point).  See NOTES.md, section 2, for the proofs of every pruning rule.
//
// build:  g++ -O3 -march=native -pthread -o padic_search padic_search.cpp
// usage:  ./padic_search L K J [--semi] [--target a b] [--threads T] [--split P] [--time SEC] [--ckpt PREFIX]
//                              [--cmax N] [--noprune] [--quiet] [--budget SEC] [--budgetnodes N] [--forcesplit D] [--first LO HI] [--noloss]
//                              [--rootlist]   (J = 1: start from the list of all n that pass the loss test at the root, NOTES 2.10)
#include <bits/stdc++.h>
#include <atomic>
#include <thread>
#include <mutex>
#include <condition_variable>
using namespace std;
typedef unsigned long long u64;
typedef long long i64;
typedef unsigned __int128 u128;
typedef unsigned int u32;
typedef unsigned char u8;

static const int MAXN = 1024, NW = MAXN / 64, MAXP = 128, MAXK = 64;
static const i64 ONE = 1LL << 60;
static const i64 NEG = -(1LL << 62);
static const u64 SATMAX = 0x3fffffffffffffffULL;

static int L, K, J, Kmain, np, N;
static bool SEMI = false, NOPRUNE = false, QUIET = false;
static u64 TA = 1, TB = 1;
static vector<u128> PLANT;   // optional: target = sum of 1/t over PLANT (gates at real scale)
static vector<int> primes;
static int Eq[MAXP];
static u32 powtab[MAXP][12];
static u32 modq[MAXP], s0[MAXP];
static i64 T_up, T_dn;
static u64 CMAX = 200000, MITMCAP = (u64)1 << 40;
struct Elem { int v; i64 up, dn; int blk, fiber, npf; int pi[4], pe[4]; u32 dl[4]; u128 pmask; };
static vector<Elem> el;
static vector<array<u64, NW>> comp;
static vector<array<i64, MAXK + 1>> ubSuf, minSuf;
static vector<int> needOff; static vector<u8> needTab;
static int singleIdx = 0; static i64 vmaxUp[MAXP];
static int rankOf[MAXP], byRank[MAXP];   // processing order of the primes: blocks are handled by descending rank
static int FIRST_LO = 0, FIRST_HI = 0;
static int keyShift[MAXP];
// residue-aware value losses (NOTES 2.7): LAM = Lagrange multiplier; an element is "surplus" if up > LAM, else "deficit".
static i64 LAM = 0; static int LIDX = 1000; static bool NOLOSS = false;
static const i64 LINF = ONE * 2; static bool MDBG = false;          // "impossible" in the loss tables
static vector<i64> surSuf;                 // max surplus of an antichain inside positions >= idx (sum of fiber maxima)
static int Loff[MAXP]; static vector<i64> Ltab;   // Ltab[Loff[q] + R] = min loss if the future elements containing q add residue R
static i64 Lmin1[MAXP], Lmin2[MAXP]; static int Larg[MAXP];

static inline u64 satmul(u64 a, u64 b) { u128 x = (u128)a * b; return x > (u128)SATMAX ? SATMAX : (u64)x; }
static inline i64 ceilInv(u64 n) { return (i64)((((u64)1 << 60) + n - 1) / n); }
static inline i64 floorInv(u64 n) { return (i64)(((u64)1 << 60) / n); }
static u32 invmod(u32 a, u32 m) { // inverse of a mod m (gcd = 1), m >= 1
    if (m == 1) return 0;
    i64 r0 = m, r1 = a % m, t0 = 0, t1 = 1;
    while (r1) { i64 q = r0 / r1; i64 r2 = r0 - q * r1; r0 = r1; r1 = r2; i64 t2 = t0 - q * t1; t0 = t1; t1 = t2; }
    return (u32)(((t0 % (i64)m) + m) % m);
}
static void factor(int t, vector<pair<int, int>>& f) { // (prime index, exponent)
    f.clear();
    for (int i = 0; i < (int)primes.size() && primes[i] * primes[i] <= t; i++) if (t % primes[i] == 0) { int e = 0; while (t % primes[i] == 0) { t /= primes[i]; e++; } f.push_back({i, e}); }
    if (t > 1) { int i = lower_bound(primes.begin(), primes.end(), t) - primes.begin(); f.push_back({i, 1}); }
}

// ---------- value bounds -------------------------------------------------------------------------------------------
// fiber of t = product of its two largest distinct primes; all elements of a fiber are multiples of that product.
// gsuf[m][c] = max sum (rounded up) of an antichain of c elements of the fiber with indices >= m (elements ascending).
static void fiberG(const vector<int>& vals, vector<vector<i64>>& gsuf) {
    int n = vals.size();
    vector<i64> up(n); for (int i = 0; i < n; i++) up[i] = ceilInv(vals[i]);
    gsuf.assign(n + 1, vector<i64>());
    bool exact = n <= 62; long steps = 0;
    vector<vector<i64>> best(n, vector<i64>(n + 1, NEG));
    if (exact) {
        vector<u64> cf(n, 0);
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (vals[j] % vals[i] == 0) { cf[i] |= 1ULL << j; cf[j] |= 1ULL << i; }
        for (int m = 0; m < n && exact; m++) {
            // DFS over antichains with minimum index m
            struct Fr { int i; u64 dead; i64 sum; int c; };
            vector<Fr> st; st.push_back({m, cf[m], up[m], 1});
            while (!st.empty()) {
                Fr f = st.back(); st.pop_back();
                if (++steps > 20000000) { exact = false; break; }
                if (f.sum > best[m][f.c]) best[m][f.c] = f.sum;
                for (int j = f.i + 1; j < n; j++) if (!(f.dead >> j & 1)) st.push_back({j, f.dead | cf[j], f.sum + up[j], f.c + 1});
            }
        }
    }
    for (int m = n; m >= 0; m--) {
        gsuf[m].assign(n - m + 1, NEG); gsuf[m][0] = 0;
        if (m == n) continue;
        if (exact) { for (int c = 1; c <= n - m; c++) { i64 x = best[m][c]; if (c < (int)gsuf[m + 1].size() && gsuf[m + 1][c] > x) x = gsuf[m + 1][c]; gsuf[m][c] = x; } }
        else { i64 sum = 0; for (int c = 1; c <= n - m; c++) { sum += up[m + c - 1]; gsuf[m][c] = sum; } } // top-c values (valid upper bound)
    }
}
static int fiberOf(int t) { vector<pair<int, int>> f; factor(t, f); int k = f.size(); return primes[f[k - 1].first] * primes[f[k - 2].first]; }
static map<vector<int>, vector<i64>> gcache;
// upper bound for the sum of a k-antichain inside vals (k = 0..kmax); result[k] = NEG if impossible
static vector<i64> ubTable(const vector<int>& vals, int kmax) {
    map<int, vector<int>> fib; for (int t : vals) fib[fiberOf(t)].push_back(t);
    vector<i64> cur(kmax + 1, NEG); cur[0] = 0;
    for (auto& kv : fib) {
        vector<int>& fv = kv.second; sort(fv.begin(), fv.end());
        auto it = gcache.find(fv);
        if (it == gcache.end()) { vector<vector<i64>> gs; fiberG(fv, gs); it = gcache.emplace(fv, gs[0]).first; }
        const vector<i64>& g = it->second;
        vector<i64> nx(kmax + 1, NEG);
        for (int k = 0; k <= kmax; k++) if (cur[k] > NEG) for (int c = 0; c < (int)g.size() && k + c <= kmax; c++) if (g[c] > NEG && cur[k] + g[c] > nx[k + c]) nx[k + c] = cur[k] + g[c];
        cur.swap(nx);
    }
    return cur;
}

// ---------- universe ----------------------------------------------------------------------------------------------
static void buildUniverse(vector<int> vals) {
    // exponent caps
    vector<pair<int, int>> f;
    for (int q = 0; q < np; q++) Eq[q] = 0;
    for (int t : vals) { factor(t, f); for (auto& pe : f) Eq[pe.first] = max(Eq[pe.first], pe.second); }
    { u64 b = TB; for (int q = 0; q < np && b > 1; q++) { int v = 0; while (b % primes[q] == 0) { b /= primes[q]; v++; } Eq[q] = max(Eq[q], v); } if (b > 1) { fprintf(stderr, "target denominator has a prime outside the table\n"); exit(1); } }
    for (u128 t : PLANT) { for (int q = 0; q < np; q++) { int v = 0; while (t % primes[q] == 0) { t /= primes[q]; v++; } Eq[q] = max(Eq[q], v); } if (t > 1) { fprintf(stderr, "planted element has a prime outside the table\n"); exit(1); } }
    for (int q = 0; q < np; q++) { if (Eq[q] > 10) { fprintf(stderr, "exponent too large\n"); exit(1); } powtab[q][0] = 1; for (int e = 1; e <= Eq[q] + 1 && e < 12; e++) powtab[q][e] = powtab[q][e - 1] * primes[q]; modq[q] = powtab[q][Eq[q]]; if (modq[q] >= 1024 && Eq[q] > 1) { fprintf(stderr, "modulus too large\n"); exit(1); } }
    for (int q = 0; q < np; q++) {
        s0[q] = 0; u64 b = TB; int v = 0; while (b % primes[q] == 0) { b /= primes[q]; v++; }
        if (v) { u32 m = powtab[q][v]; u32 x = (u32)((u64)((m - TA % m) % m) * invmod((u32)(b % m), m) % m); s0[q] = (u32)((u64)x * powtab[q][Eq[q] - v] % modq[q]); }
        if (!PLANT.empty()) { u32 acc = 0; for (u128 t : PLANT) { int w = 0; u128 c = t; while (c % primes[q] == 0) { c /= primes[q]; w++; } if (!w) continue; u32 m = powtab[q][w];
                u32 d = (u32)((u64)invmod((u32)(c % m), m) * powtab[q][Eq[q] - w] % modq[q]); acc = (acc + d) % modq[q]; }
            s0[q] = (modq[q] - acc) % modq[q]; }
    }
    el.clear();
    for (int t : vals) {
        factor(t, f); Elem e; e.v = t; e.up = ceilInv(t); e.dn = floorInv(t); e.npf = f.size(); e.pmask = 0;
        if (e.npf > 4 || e.npf < 2) { fprintf(stderr, "bad element %d\n", t); exit(1); }
        for (int j = 0; j < e.npf; j++) {
            int q = f[j].first, v = f[j].second; e.pi[j] = q; e.pe[j] = v; e.pmask |= (u128)1 << q;
            u32 m = powtab[q][v]; u32 cof = (u32)((t / (int)m) % m);
            e.dl[j] = (u32)((u64)invmod(cof, m) * powtab[q][Eq[q] - v] % modq[q]);
        }
        { int a = -1, b = -1; for (int j = 0; j < e.npf; j++) { int r = rankOf[f[j].first]; if (r > a) { b = a; a = r; } else if (r > b) b = r; } e.blk = a; e.fiber = b; }
        el.push_back(e);
    }
    sort(el.begin(), el.end(), [](const Elem& a, const Elem& b) { if (a.blk != b.blk) return a.blk > b.blk; if (a.fiber != b.fiber) return a.fiber < b.fiber; return a.v < b.v; });
    N = el.size(); if (N > MAXN) { fprintf(stderr, "universe too large\n"); exit(1); }
    comp.assign(N, array<u64, NW>()); for (auto& c : comp) c.fill(0);
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) if (i != j && (el[i].v % el[j].v == 0 || el[j].v % el[i].v == 0)) comp[i][j >> 6] |= 1ULL << (j & 63);
    // value tables
    ubSuf.assign(N + 2, array<i64, MAXK + 1>()); minSuf.assign(N + 2, array<i64, MAXK + 1>());
    for (auto& a : ubSuf) a.fill(NEG); for (auto& a : minSuf) a.fill(ONE * 4);
    ubSuf[N][0] = 0; ubSuf[N + 1][0] = 0; minSuf[N][0] = 0; minSuf[N + 1][0] = 0;
    vector<int> fs; for (int i = 0; i < N; i++) if (i == 0 || el[i].fiber != el[i - 1].fiber || el[i].blk != el[i - 1].blk) fs.push_back(i);
    fs.push_back(N);
    array<i64, MAXK + 1> nxt; nxt.fill(NEG); nxt[0] = 0;
    for (int fi = (int)fs.size() - 2; fi >= 0; fi--) {
        int a = fs[fi], b = fs[fi + 1]; vector<int> fv; for (int i = a; i < b; i++) fv.push_back(el[i].v);
        vector<vector<i64>> gs; fiberG(fv, gs);
        for (int i = a; i < b; i++) { auto& u = ubSuf[i]; u.fill(NEG); const vector<i64>& g = gs[i - a];
            for (int c = 0; c < (int)g.size() && c <= Kmain; c++) if (g[c] > NEG) for (int k = c; k <= Kmain; k++) if (nxt[k - c] > NEG && g[c] + nxt[k - c] > u[k]) u[k] = g[c] + nxt[k - c]; }
        nxt = ubSuf[a];
    }
    { vector<i64> sm; // smallest dn values of the suffix, ascending
      for (int i = N - 1; i >= 0; i--) { sm.insert(lower_bound(sm.begin(), sm.end(), el[i].dn), el[i].dn); if ((int)sm.size() > Kmain) sm.pop_back();
        i64 sum = 0; minSuf[i][0] = 0; for (int k = 1; k <= Kmain; k++) { if (k <= (int)sm.size()) { sum += sm[k - 1]; minSuf[i][k] = sum; } else minSuf[i][k] = ONE * 4; } } }
    for (int q = 0; q < np; q++) vmaxUp[q] = 0; for (auto& e : el) for (int j = 0; j < e.npf; j++) if (e.up > vmaxUp[e.pi[j]]) vmaxUp[e.pi[j]] = e.up;
    singleIdx = 0; while (singleIdx + 1 < np && (long)primes[singleIdx] * primes[singleIdx + 1] * 2 <= L) singleIdx++;
    { int tot = 0; for (int r = 0; r < np; r++) { int q = byRank[r]; int w = Eq[q] <= 1 ? 1 : Eq[q] <= 3 ? 2 : Eq[q] <= 7 ? 3 : 4; keyShift[q] = tot; tot += w; if (q >= 9 && Eq[q] > 1) { fprintf(stderr, "exponent > 1 for a prime beyond the 9th: unsupported\n"); exit(1); } }
      if (tot > 128) { fprintf(stderr, "candidate key too wide\n"); exit(1); } }
    // residue need tables: needTab[needOff[i] + r] = min number of elements of the block of i, at positions >= i, with delta sum = r
    needOff.assign(N + 1, 0); needTab.clear();
    { int tot = 0; for (int i = 0; i < N; i++) { needOff[i] = tot; tot += modq[byRank[el[i].blk]]; } needTab.assign(tot, 255);
      for (int i = N - 1; i >= 0; i--) { int q = byRank[el[i].blk]; u32 m = modq[q]; u8* cur = &needTab[needOff[i]]; u32 d = 0; for (int j = 0; j < el[i].npf; j++) if (el[i].pi[j] == q) d = el[i].dl[j];
        bool last = (i == N - 1) || el[i + 1].blk != el[i].blk; const u8* nx = last ? nullptr : &needTab[needOff[i + 1]];
        for (u32 r = 0; r < m; r++) { u8 a = last ? (r == 0 ? 0 : 255) : nx[r]; u32 r2 = (r + m - d) % m; u8 b = last ? (r2 == 0 ? 0 : 255) : nx[r2]; if (b < 255 && b + 1 < a) a = b + 1; cur[r] = a; } } }
}

static void buildLossTables() {
    surSuf.assign(N + 2, 0); Ltab.clear(); for (int q = 0; q < np; q++) { Loff[q] = -1; Lmin1[q] = Lmin2[q] = 0; Larg[q] = 0; }
    LIDX = 1000; if (NOLOSS || N == 0) return;
    LAM = ubSuf[0][Kmain] - ubSuf[0][Kmain - 1]; if (LAM <= 0 || ubSuf[0][Kmain - 1] <= NEG / 2) { LAM = 0; return; }
    // LIDX: every element with two primes of index >= LIDX is a deficit element, none has three such primes,
    // and all primes of index < LIDX are processed after every prime of index >= LIDX
    for (int i = 0; i + 2 < np; i++) { bool ok = (i64)primes[i] * primes[i + 1] * primes[i + 2] > L && ceilInv((u64)primes[i] * primes[i + 1]) < LAM;
        for (int a = i; a < np && ok; a++) for (int b = 0; b < i; b++) if (rankOf[b] > rankOf[a]) { ok = false; break; }
        if (ok) { LIDX = i; break; } }
    if (LIDX >= np) { LIDX = 1000; return; }
    auto sur = [&](int i) { return el[i].up > LAM ? el[i].up - LAM : (i64)0; };
    // surSuf: per fiber, max antichain surplus among positions >= idx
    { int i = N - 1; i64 later = 0;
      while (i >= 0) { int b = i, a = i; while (a > 0 && el[a - 1].fiber == el[i].fiber && el[a - 1].blk == el[i].blk) a--;
          vector<int> sp; for (int j = a; j <= b; j++) if (sur(j) > 0) sp.push_back(j);
          int m = sp.size(); if (m > 20) { fprintf(stderr, "too many surplus elements in a fiber\n"); exit(1); }
          vector<i64> best(b - a + 2, 0);   // best[k]: max antichain surplus among positions >= a + k
          for (int mask = 1; mask < (1 << m); mask++) { bool anti = true; i64 sum = 0; int lowpos = -1;
              for (int x = 0; x < m && anti; x++) if (mask >> x & 1) { if (lowpos < 0) lowpos = sp[x]; sum += sur(sp[x]); for (int y = x + 1; y < m; y++) if ((mask >> y & 1) && el[sp[y]].v % el[sp[x]].v == 0) { anti = false; break; } }
              if (anti && sum > best[lowpos - a]) best[lowpos - a] = sum; }
          for (int k = b - a; k >= 0; k--) { if (best[k + 1] > best[k]) best[k] = best[k + 1]; surSuf[a + k] = best[k] + later; }
          later += best[0]; i = a - 1; } }
    // per-prime cost tables
    for (int q = LIDX; q < np; q++) {
        u32 m = modq[q]; vector<int> sp, df;
        for (int i = 0; i < N; i++) { bool has = false; for (int j = 0; j < el[i].npf; j++) if (el[i].pi[j] == q) has = true; if (!has) continue;
            if (sur(i) > 0) { if (byRank[el[i].blk] != q) { fprintf(stderr, "surplus element outside its block\n"); exit(1); } sp.push_back(i); } else df.push_back(i); }
        if (sp.size() > 22) { fprintf(stderr, "too many surplus elements in a block\n"); exit(1); }
        auto dl = [&](int i) { for (int j = 0; j < el[i].npf; j++) if (el[i].pi[j] == q) return el[i].dl[j]; return (u32)0; };
        i64 surmax = 0; { map<pair<int,int>, vector<int>> fb; for (int i : sp) fb[{el[i].blk, el[i].fiber}].push_back(i);
            for (auto& kv : fb) { auto& v = kv.second; int k = v.size(); i64 bst = 0; for (int mask = 1; mask < (1 << k); mask++) { bool anti = true; i64 sum = 0; for (int x = 0; x < k && anti; x++) if (mask >> x & 1) { sum += sur(v[x]); for (int y = x + 1; y < k; y++) if ((mask >> y & 1) && (el[v[y]].v % el[v[x]].v == 0 || el[v[x]].v % el[v[y]].v == 0)) { anti = false; break; } } if (anti && sum > bst) bst = sum; } surmax += bst; } }
        const i64 INF = LINF; vector<i64> cost(m, INF); int k = sp.size();
        for (int mask = 0; mask < (1 << k); mask++) { bool anti = true; i64 sum = 0; u32 r = 0;
            for (int x = 0; x < k && anti; x++) if (mask >> x & 1) { sum += sur(sp[x]); r = (r + dl(sp[x])) % m; for (int y = x + 1; y < k; y++) if ((mask >> y & 1) && (el[sp[y]].v % el[sp[x]].v == 0 || el[sp[x]].v % el[sp[y]].v == 0)) { anti = false; break; } }
            if (anti && surmax - sum < cost[r]) cost[r] = surmax - sum; }
        for (int i : df) { int big = 0; for (int j = 0; j < el[i].npf; j++) if (el[i].pi[j] >= LIDX) big++; i64 w = (LAM - el[i].up) / (big >= 2 ? 2 : 1); if (w < 0) w = 0; u32 d = dl(i);
            vector<i64> nx(cost); for (u32 r = 0; r < m; r++) { i64 c = cost[(r + m - d) % m]; if (c < INF && c + w < nx[r]) nx[r] = c + w; } cost.swap(nx); }
        Loff[q] = Ltab.size(); for (u32 r = 0; r < m; r++) Ltab.push_back(cost[r]);
        Lmin1[q] = INF; Lmin2[q] = INF; Larg[q] = 0; for (u32 r = 0; r < m; r++) { if (cost[r] < Lmin1[q]) { Lmin2[q] = Lmin1[q]; Lmin1[q] = cost[r]; Larg[q] = r; } else if (cost[r] < Lmin2[q]) Lmin2[q] = cost[r]; }
    }
}

// ---------- search ------------------------------------------------------------------------------------------------
struct Cand { u128 mask; u128 key; u64 nsat; u8 ex[9]; };   // key: exponents in processing order (descending sort = trie order)
struct Ctx { bool mat; const Cand* lp; int ln; int ldepth; u64 ncur; i64 LO; u128 allmask; int chkB0; u64 chkN; };
struct Part { u128 mask; u64 nsat; i64 loss; u32 r[4]; u8 ex[9]; u8 npr; };

static mutex outMu; static FILE* solFile = nullptr;
static atomic<long> gSol(0); static atomic<bool> stopFlag(false);
static chrono::steady_clock::time_point tStart; static long timeLimit = 0;
static int NPRIMES = 1000;          // optional restriction: n has at most NPRIMES distinct primes (gates only)
static size_t SIDECAP = 1 << 21;
static long BUDGETMS = 0; static u64 BUDGETNODES = 0; static int FORCESPLIT = 0;
struct Searcher; static vector<Searcher*> allS; static int WATCH = 0;
static bool ROOTLIST = false; static vector<Cand> rootCands;   // --rootlist (NOTES 2.10): all n passing the exact loss test at the root


struct Searcher {
    u32 s[MAXP]; int nz;
    int chosen[MAXK + 2]; int nch;
    u64 dead[MAXK + 2][NW];
    int Upi[MAXP], Ue[MAXP], nU; u8 Uexp[MAXP];
    vector<Cand> buf[MAXK + 3];
    struct KB { u64 k; i64 loss; u32 i; };
    vector<Part> PA, PB; vector<KB> keysB;
    u64 nodes = 0, leaves = 0, mats = 0, matcand = 0, matfail = 0, matskip = 0;
    static const int NB = 256;
    const short* forced = nullptr; int flen = 0, fpos = 0;
    bool aborted = false, hasDeadline = false; chrono::steady_clock::time_point deadline; u64 nodeBudget = 0, nodes0 = 0;
    vector<string> solbuf;
    inline void checkTime() { if (stopFlag) aborted = true; else if (hasDeadline && chrono::steady_clock::now() >= deadline) aborted = true; else if (nodeBudget && nodes - nodes0 > nodeBudget) aborted = true; }
    Cand rootCand;
    // value budget of the current node (NOTES 2.6): any R' <= bR further "single-cover" primes cost at least their loss
    i64 bSlack0; int nIdx, nK, nRc; i64 nCu;

    static inline int candExp(const Cand& c, int q) { return (c.mask >> q & 1) ? (q < 9 ? c.ex[q] : 1) : 0; }
    static u32 prodExcept(u128 mask, const u8* ex, int q, u32 m) {
        u32 P = 1 % m; u64 w[2] = {(u64)mask, (u64)(mask >> 64)};
        for (int h = 0; h < 2; h++) { u64 x = w[h]; while (x) { int j = __builtin_ctzll(x) + 64 * h; x &= x - 1; if (j != q) { u32 pw = j < 9 ? powtab[j][ex[j]] : (u32)primes[j]; P = (u32)((u64)P * (pw % m) % m); } } }
        return P;
    }
    bool indepOK(const Cand& c, int from) const {
        for (int i = from; i < nch; i++) { const Elem& t = el[chosen[i]]; if (t.pmask & ~c.mask) continue; bool div = true; for (int j = 0; j < t.npf; j++) if (t.pe[j] > 1 && candExp(c, t.pi[j]) < t.pe[j]) { div = false; break; } if (div) return false; }
        return true;
    }
    void setList(Ctx& c) { u64 nmin = SATMAX; for (int i = 0; i < c.ln; i++) if (c.lp[i].nsat < nmin) nmin = c.lp[i].nsat; if (nmin < (u64)L + 1) nmin = L + 1; i64 lo = T_dn - ceilInv(nmin); if (lo > c.LO) c.LO = lo; }
    static inline void setKey(Cand& c) { u128 k = 0; u64 w[2] = {(u64)c.mask, (u64)(c.mask >> 64)}; for (int h = 0; h < 2; h++) { u64 x = w[h]; while (x) { int j = __builtin_ctzll(x) + 64 * h; x &= x - 1; k |= (u128)(j < 9 ? c.ex[j] : 1) << keyShift[j]; } } c.key = k; }
    u32 reqState(const Cand& c, int q) const { int e = candExp(c, q); if (!e) return 0; u32 m = powtab[q][e]; u32 P = prodExcept(c.mask, c.ex, q, m); u32 u = (m - invmod(P, m)) % m; return (u32)((u64)u * powtab[q][Eq[q] - e] % modq[q]); }
    // node context for the value budget:  sum(future) <= LAM*kleft + surSuf[idx] - (losses of the primes with rank < nRc)
    void setBudget(int idx, int kleft, i64 cu) { nIdx = idx; nK = kleft; nCu = cu; nRc = idx < N ? el[idx].blk : 0; bSlack0 = LIDX < np ? cu + LAM * kleft + surSuf[idx] - T_dn : ONE; }
    inline i64 Lq(int q, u32 R) const { return Ltab[Loff[q] + R]; }
    inline i64 outCost(int q) const { u32 m = modq[q]; return Lq(q, (m - s[q]) % m); }
    // cheapest loss when q divides n with exponent e (final state has valuation E-e)
    i64 inCost(int q, int e) const {
        u32 m = modq[q];
        if (Eq[q] == 1) { u32 bad = (m - s[q]) % m; return (u32)Larg[q] != bad ? Lmin1[q] : Lmin2[q]; }
        i64 best = LINF; u32 pw = powtab[q][Eq[q] - e]; u32 p = primes[q];
        for (u32 f = pw; f < m; f += pw) { if ((f / pw) % p == 0) continue; i64 c = Lq(q, (f + m - s[q]) % m); if (c < best) best = c; }
        return best;
    }
    // sum of the finite out-costs of the primes of rank < rc; infm = primes that cannot be left out of n
    i64 lossBase(int rc, u128& infm) const { infm = 0; if (LIDX >= np) return 0; i64 t = 0; for (int q = LIDX; q < np; q++) if (rankOf[q] < rc) { i64 o = outCost(q); if (o >= LINF) infm |= (u128)1 << q; else t += o; } return t; }
    // exact loss of a candidate (primes of rank < rc), given base = lossBase(rc)
    bool candLossOK(const Cand& cd, int rc, i64 base, u128 infm) const {
        if (LIDX >= np) return true; if (infm & ~cd.mask) return false; i64 t = base; u64 w[2] = {(u64)cd.mask, (u64)(cd.mask >> 64)};
        for (int h = 0; h < 2; h++) { u64 x = w[h]; while (x) { int j = __builtin_ctzll(x) + 64 * h; x &= x - 1; if (j < LIDX || rankOf[j] >= rc) continue; u32 m = modq[j]; u32 req = reqState(cd, j); i64 lr = Lq(j, (req + m - s[j]) % m); if (lr >= LINF) return false; t += lr; if (!(infm >> j & 1)) t -= outCost(j); } }
        return t <= bSlack0 + ceilInv(max(cd.nsat, (u64)L + 1));
    }
    // the list is sorted by key (descending): all candidates of the current range agree on every finalized prime, hence
    // their exponents of the next prime q are non-increasing along the range.
    bool filterAt(int q, Ctx& c, int depth, bool& own) {
        u32 sq = s[q]; const Cand* a = c.lp; int n = c.ln;
        if (sq == 0) {
            if (candExp(a[0], q) == 0) return true;            // no candidate contains q
            int lo = 0, hi = n; while (lo < hi) { int mid = (lo + hi) >> 1; if (candExp(a[mid], q) > 0) lo = mid + 1; else hi = mid; }
            c.lp = a + lo; c.ln = n - lo; if (c.ln && c.ln <= 64) setList(c);
            return c.ln > 0;
        }
        int v = 0; { u32 x = sq; while (x % primes[q] == 0) { x /= primes[q]; v++; } }
        int e = Eq[q] - v; u32 pw = powtab[q][Eq[q] - e], m = powtab[q][e], u = sq / pw;
        int lo = 0, hi = n; while (lo < hi) { int mid = (lo + hi) >> 1; if (candExp(a[mid], q) > e) lo = mid + 1; else hi = mid; }
        int first = lo; hi = n; while (lo < hi) { int mid = (lo + hi) >> 1; if (candExp(a[mid], q) >= e) lo = mid + 1; else hi = mid; }
        int last = lo; if (first == last) { c.ln = 0; return false; }
        vector<Cand>& B = buf[depth]; if (!own) { if ((int)B.size() < last - first) B.resize(last - first); }
        Cand* dst = B.data(); int w = 0; tFilt += last - first; u128 linf; i64 lbase = lossBase(nRc, linf);
        for (int i = first; i < last; i++) {
            const Cand cd = a[i]; u32 P = prodExcept(cd.mask, cd.ex, q, m); bool keep = ((u64)u * P + 1) % m == 0;
            if (keep && c.ldepth < nch) keep = indepOK(cd, c.ldepth);
            if (keep) keep = candLossOK(cd, nRc, lbase, linf);
            if (keep) dst[w++] = cd;
        }
        c.lp = dst; c.ln = w; own = true; c.ldepth = nch; if (w) setList(c);
        return w > 0;
    }
    // re-check a short list against the elements chosen since it was last checked, and against the value budget
    bool recheck(Ctx& c, int depth, bool& own, int rk) {
        vector<Cand>& B = buf[depth]; if (!own) { if ((int)B.size() < c.ln) B.resize(c.ln); }
        Cand* dst = B.data(); int w = 0; u128 linf; i64 lbase = lossBase(nRc, linf);
        for (int i = 0; i < c.ln; i++) { const Cand cd = c.lp[i]; if (indepOK(cd, c.ldepth) && candLossOK(cd, nRc, lbase, linf)) dst[w++] = cd; }
        c.lp = dst; c.ln = w; own = true; c.ldepth = nch; if (w) setList(c);
        return w > 0;
    }
    bool finalizeU(int q, Ctx& c) {
        if (s[q] == 0) return true;
        if (nU >= NPRIMES) return false;
        int v = 0; u32 x = s[q]; while (x % primes[q] == 0) { x /= primes[q]; v++; }
        int e = Eq[q] - v; Upi[nU] = q; Ue[nU] = e; nU++; Uexp[q] = e;
        c.ncur = satmul(c.ncur, powtab[q][e]);
        for (int i = 0; i < nch; i++) { const Elem& t = el[chosen[i]]; bool div = true; for (int j = 0; j < t.npf; j++) if (Uexp[t.pi[j]] < t.pe[j]) { div = false; break; } if (div) return false; }
        c.LO = T_dn - ceilInv(max(c.ncur, (u64)L + 1));
        return true;
    }
    // products over the primes Q; each prime is either left out (cost oc[q]) or taken with exponent e (cost ic[q][e]); costs are
    // relative to the cheaper option, and parts whose cost exceeds the slack are dropped.
    bool genParts(const vector<int>& Q, const int* mx, int nm, const u32* M, i64 slackMax, const i64* oc, const i64 (*ic)[12], vector<Part>& out) {
        out.clear(); Part p0; p0.mask = 0; p0.nsat = 1; p0.loss = 0; p0.npr = 0; for (int k = 0; k < 4; k++) p0.r[k] = k < nm ? 1 % M[k] : 0; memset(p0.ex, 0, 9); out.push_back(p0);
        for (int q : Q) { size_t n0 = out.size();
            for (int e = 1; e <= mx[q]; e++) { i64 lq = ic[q][e]; if (lq > slackMax) continue; for (size_t i = 0; i < n0; i++) {
                Part p = out[i]; if (p.npr + nU >= NPRIMES) continue; p.loss += lq; if (p.loss > slackMax) continue;
                p.npr++; p.mask |= (u128)1 << q; if (q < 9) p.ex[q] = e; p.nsat = satmul(p.nsat, powtab[q][e]); for (int k = 0; k < nm; k++) p.r[k] = (u32)((u64)p.r[k] * (powtab[q][e] % M[k]) % M[k]);
                out.push_back(p); if (out.size() > SIDECAP) return false; } }
            if (oc[q] > 0) { size_t w = 0; for (size_t i = 0; i < out.size(); i++) { if (i < n0) { out[i].loss += oc[q]; if (out[i].loss > slackMax) continue; } out[w++] = out[i]; } out.resize(w); } }
        return true;
    }
    // list all n = ncur * m, m over primes with index < b0, consistent with every finalized prime. false = no candidate.
    bool materialize(int b0, Ctx& c, int depth, bool& own, bool force) {
        checkTime(); if (aborted) return false;
        int mx[MAXP]; for (int q = 0; q < np; q++) mx[q] = rankOf[q] < b0 ? Eq[q] : 0;
        for (int i = 0; i < nch; i++) { const Elem& t = el[chosen[i]]; int unf = -1, nunf = 0; bool fit = true;
            for (int j = 0; j < t.npf; j++) { if (rankOf[t.pi[j]] < b0) { nunf++; unf = j; } else if (Uexp[t.pi[j]] < t.pe[j]) fit = false; }
            if (fit && nunf == 1) mx[t.pi[unf]] = min(mx[t.pi[unf]], t.pe[unf] - 1); }
        i64 slackMax = bSlack0 + ceilInv(max(c.ncur, (u64)L + 1)); if (slackMax < 0) return false;
        // in/out costs of every unfinalized prime, relative to its cheaper option; constBase = sum of the cheaper options
        static thread_local i64 oc[MAXP], ic[MAXP][12]; i64 constBase = 0;
        for (int q = 0; q < np; q++) { oc[q] = 0; for (int e = 1; e <= Eq[q]; e++) ic[q][e] = 0; if (rankOf[q] >= b0 || q < LIDX || LIDX >= np) continue;
            i64 o = outCost(q); if (mx[q] == 0) { if (o >= LINF) return false; constBase += o; continue; }
            i64 mn = o; for (int e = 1; e <= mx[q]; e++) { ic[q][e] = inCost(q, e); if (ic[q][e] < mn) mn = ic[q][e]; }
            if (mn >= LINF) return false; constBase += mn; oc[q] = o - mn; for (int e = 1; e <= mx[q]; e++) ic[q][e] -= mn; }
        slackMax -= constBase; if (slackMax < 0) return false;
        u64 estA = 1;
        if (!force) { // estimate the number of candidates: knapsack count with costs rounded down to 64 buckets
            u64 dp[NB + 1], nd[NB + 1]; memset(dp, 0, sizeof dp); dp[0] = 1; i64 bucket = slackMax / NB + 1; u64 cnt = 1;
            for (int q = 0; q < np; q++) if (mx[q] > 0) { bool free = oc[q] == 0; for (int e = 1; e <= mx[q]; e++) if (ic[q][e] != 0) free = false;
                if (free) { cnt = satmul(cnt, 1 + mx[q]); continue; }
                memset(nd, 0, sizeof nd); i64 wo = oc[q] / bucket;
                for (int x = 0; x <= NB; x++) if (dp[x]) { if (x + wo <= NB) { nd[x + wo] += dp[x]; if (nd[x + wo] > SATMAX) nd[x + wo] = SATMAX; } for (int e = 1; e <= mx[q]; e++) { i64 wi = ic[q][e] / bucket; if (x + wi <= NB) { nd[x + wi] += dp[x]; if (nd[x + wi] > SATMAX) nd[x + wi] = SATMAX; } } }
                memcpy(dp, nd, sizeof dp); }
            u64 ec = 0; for (int x = 0; x <= NB; x++) { ec += dp[x]; if (ec > SATMAX) ec = SATMAX; }
            c.chkB0 = b0; c.chkN = c.ncur; estA = ec;
            if (ec == 0) return false;
            if (MDBG) fprintf(stderr, "est nch=%d nU=%d b0=%d ncur=%llu cntfree=%llu ec=%llu slack=%lld\n", nch, nU, b0, (unsigned long long)c.ncur, (unsigned long long)cnt, (unsigned long long)ec, (long long)slackMax);
            if (NPRIMES >= 1000 && (satmul(cnt, ec) > satmul(CMAX, c.ncur) || satmul(cnt, ec) > MITMCAP)) return true;
        }
        int nm = min(nU, 4); u32 M[4], rho[4]; u32 Mall[MAXP], rhoall[MAXP];
        u128 umask = 0; u8 uex[9]; memset(uex, 0, 9);
        for (int i = 0; i < nU; i++) { umask |= (u128)1 << Upi[i]; if (Upi[i] < 9) uex[Upi[i]] = Ue[i]; }
        for (int i = 0; i < nU; i++) { int q = Upi[i]; u32 m = powtab[q][Ue[i]]; u32 u = s[q] / powtab[q][Eq[q] - Ue[i]] % m; u32 P = prodExcept(umask, uex, q, m);
            Mall[i] = m; rhoall[i] = (m - invmod((u32)((u64)u * P % m), m)) % m; if (i < 4) { M[i] = m; rho[i] = rhoall[i]; } }
        vector<int> QA, QB;
        { // split the unfinalized primes over the two sides, balancing the estimated numbers of parts (bucketed knapsack counts)
          vector<int> Q; for (int q = 0; q < np; q++) if (mx[q] > 0) Q.push_back(q);
          if (nm == 0) QA = Q;
          else { u64 dA[NB + 1], dB[NB + 1], nd[NB + 1]; memset(dA, 0, sizeof dA); memset(dB, 0, sizeof dB); dA[0] = dB[0] = 1; u64 ta = 1, tb = 1; i64 bucket = slackMax / NB + 1;
              for (int q : Q) { bool toA = ta <= tb; u64* d = toA ? dA : dB; (toA ? QA : QB).push_back(q);
                  memset(nd, 0, sizeof nd); i64 wo = oc[q] / bucket;
                  for (int x = 0; x <= NB; x++) if (d[x]) { if (x + wo <= NB) { nd[x + wo] += d[x]; if (nd[x + wo] > SATMAX) nd[x + wo] = SATMAX; } for (int e = 1; e <= mx[q]; e++) { i64 wi = ic[q][e] / bucket; if (x + wi <= NB) { nd[x + wi] += d[x]; if (nd[x + wi] > SATMAX) nd[x + wi] = SATMAX; } } }
                  memcpy(d, nd, sizeof nd); u64 t = 0; for (int x = 0; x <= NB; x++) { t += d[x]; if (t > SATMAX) t = SATMAX; } (toA ? ta : tb) = t; }
              // the bucketed counts are upper bounds for the side sizes: skip a materialization that would overflow anyway
              if (!force && (ta > 4 * (u64)SIDECAP || tb > 4 * (u64)SIDECAP)) { matskip++; return true; } } }
        (void)estA;
        if (!genParts(QA, mx, nm, M, slackMax, oc, ic, PA) || !genParts(QB, mx, nm, M, slackMax, oc, ic, PB)) { if (force) { fprintf(stderr, "forced materialization overflow\n"); exit(1); } matfail++; return true; }
        mats++; tPA += PA.size(); tPB += PB.size();
        if (MDBG) fprintf(stderr, "  mat PA=%zu PB=%zu QA=%zu QB=%zu\n", PA.size(), PB.size(), QA.size(), QB.size());
        auto key = [&](const u32* r) { u64 k = 0; for (int i = 0; i < nm; i++) k = k << 10 | r[i]; return k; };
        keysB.clear(); for (size_t i = 0; i < PB.size(); i++) keysB.push_back({key(PB[i].r), PB[i].loss, (u32)i});
        sort(keysB.begin(), keysB.end(), [](const KB& x, const KB& y) { return x.k != y.k ? x.k < y.k : x.loss < y.loss; });
        vector<Cand>& B = buf[depth]; B.clear(); bool over = false; u128 linf; i64 lbase = lossBase(b0, linf);
        for (size_t ia = 0; ia < PA.size() && !over; ia++) {
            const Part& a = PA[ia]; u32 need[4]; for (int i = 0; i < nm; i++) need[i] = (u32)((u64)rho[i] * invmod(a.r[i], M[i]) % M[i]);
            if ((ia & 255) == 0) { checkTime(); if (aborted) return false; }
            u64 k = key(need); auto it = lower_bound(keysB.begin(), keysB.end(), k, [](const KB& x, u64 kk) { return x.k < kk; });
            for (; it != keysB.end() && it->k == k && it->loss + a.loss <= slackMax; ++it) {
                const Part& b = PB[it->i]; if (a.npr + b.npr + nU > NPRIMES) continue;
                Cand cd; cd.mask = a.mask | b.mask; for (int j = 0; j < 9; j++) cd.ex[j] = a.ex[j] | b.ex[j];
                bool ok = true; for (int i = 4; i < nU && ok; i++) { u32 P = prodExcept(cd.mask, cd.ex, -1, Mall[i]); ok = (P == rhoall[i] % Mall[i]); }
                if (!ok) continue;
                cd.nsat = satmul(c.ncur, satmul(a.nsat, b.nsat)); if (J >= 1 && cd.nsat <= (u64)L) continue;
                cd.mask |= umask; for (int j = 0; j < 9; j++) cd.ex[j] |= uex[j];
                if (!indepOK(cd, 0)) continue;
                if (!candLossOK(cd, b0, lbase, linf)) continue;
                B.push_back(cd); if (!force && B.size() > 4 * CMAX) { over = true; break; }
            }
        }
        if (over) { B.clear(); matfail++; return true; }
        matcand += B.size(); for (auto& cd : B) setKey(cd); sort(B.begin(), B.end(), [](const Cand& x, const Cand& y) { return x.key > y.key; });
        c.mat = true; c.lp = B.data(); c.ln = B.size(); own = true; c.ldepth = nch; if (c.ln) setList(c);
        return c.ln > 0;
    }
    // finalize primes hi, hi-1, ..., lo
    bool cross(int hi, int lo, Ctx& c, int depth, bool& own) {
        if (c.mat && c.ln == 1 && c.lp[0].mask == 0) { if (nz == 0) return true; for (int r = hi; r >= lo; r--) if (s[byRank[r]]) return false; return true; }
        for (int r = hi; r >= lo; r--) { int q = byRank[r]; if (c.mat) { if (!filterAt(q, c, depth, own)) return false; } else if (!finalizeU(q, c)) return false; }
        if (!c.mat && J == 1 && (c.ncur != c.chkN || lo + 3 <= c.chkB0 || lo == 0)) { if (!materialize(lo, c, depth, own, false)) return false; }
        return true;
    }
    bool blockFeasible(int pos, int kleft, const Ctx& c) const {
        int q = byRank[el[pos].blk]; u32 sq = s[q]; if (!sq || !c.mat || c.ln > 8) return true; u32 m = modq[q]; const u8* nt = &needTab[needOff[pos]];
        for (int i = 0; i < c.ln; i++) { u32 r = reqState(c.lp[i], q); if (nt[(r + m - sq) % m] <= kleft) return true; }
        return false;
    }
    inline void apply(const Elem& e) { for (int j = 0; j < e.npf; j++) { int q = e.pi[j]; u32 o = s[q]; u32 x = o + e.dl[j]; if (x >= modq[q]) x -= modq[q]; s[q] = x; nz += (x != 0) - (o != 0); } }
    inline void undo(const Elem& e) { for (int j = 0; j < e.npf; j++) { int q = e.pi[j]; u32 o = s[q]; u32 x = o + modq[q] - e.dl[j]; if (x >= modq[q]) x -= modq[q]; s[q] = x; nz += (x != 0) - (o != 0); } }

    void solution(const Cand* cd, i64 cu, i64 cdn) {
        // fixed-point sanity (the local conditions make the sum an integer shift of the target)
        if (J == 1) { if (cu + ceilInv(cd->nsat) + 128 < T_dn || cdn > T_up + 128) return; } else { if (cu + 128 < T_dn || cdn > T_up + 128) return; }
        vector<int> v; for (int i = 0; i < nch; i++) v.push_back(el[chosen[i]].v); sort(v.begin(), v.end());
        string sline = "SOL"; for (int x : v) sline += " " + to_string(x);
        if (J == 1) { // n as an exact decimal
            vector<u32> big(1, 1); u64 w[2] = {(u64)cd->mask, (u64)(cd->mask >> 64)};
            for (int h = 0; h < 2; h++) { u64 x = w[h]; while (x) { int j = __builtin_ctzll(x) + 64 * h; x &= x - 1; u32 pw = j < 9 ? powtab[j][cd->ex[j]] : (u32)primes[j]; u64 carry = 0; for (auto& d : big) { u64 t = (u64)d * pw + carry; d = (u32)(t % 1000000000ULL); carry = t / 1000000000ULL; } if (carry) big.push_back((u32)carry); } }
            char tmp[16]; snprintf(tmp, sizeof tmp, "%u", big.back()); sline += " "; sline += tmp; for (int i = (int)big.size() - 2; i >= 0; i--) { snprintf(tmp, sizeof tmp, "%09u", big[i]); sline += tmp; }
        }
        solbuf.push_back(sline);
    }
    void leaf(int idx, i64 cu, i64 cdn, Ctx c) {
        leaves++; if (J == 0 && nz != 0) return;
        int depth = nch, nU0 = nU; bool own = false; setBudget(N, 0, cu);
        bool ok = cross(el[idx].blk, 0, c, depth, own);
        if (ok && !c.mat) ok = materialize(0, c, depth, own, true);
        if (ok) for (int i = 0; i < c.ln; i++) { if (c.ldepth < nch && !indepOK(c.lp[i], c.ldepth)) continue; solution(&c.lp[i], cu, cdn); }
        while (nU > nU0) { --nU; Uexp[Upi[nU]] = 0; }
    }
    void rec(int pos, int kleft, i64 cu, i64 cdn, Ctx c) {
        nodes++; if ((nodes & 0x3ff) == 0 || nodeBudget) checkTime();
        if (aborted) return;
        int depth = nch, nU0 = nU; bool own = false;
        if (pos < N && !blockFeasible(pos, kleft, c)) return;
        if (c.mat && c.ln <= 32 && pos < N && LIDX < np) { setBudget(pos, kleft, cu); if (!recheck(c, depth, own, 0)) return; }
        for (int idx = pos; idx < N; idx++) {
            int hi = idx == 0 ? np - 1 : el[idx - 1].blk;
            if (hi > el[idx].blk) { setBudget(idx, kleft, cu); if (!cross(hi, el[idx].blk + 1, c, depth, own)) break; }
            if (cu + ubSuf[idx][kleft] < c.LO) break;
            if (fpos < flen) { if (idx != forced[fpos]) continue; }
            if (dead[depth][idx >> 6] >> (idx & 63) & 1) continue;
            const Elem& e = el[idx]; i64 nu = cu + e.up, nd = cdn + e.dn;
            if (nu + ubSuf[idx + 1][kleft - 1] < c.LO) continue;
            if (nd + minSuf[idx + 1][kleft - 1] > T_up) continue;
            bool wasForced = fpos < flen; if (wasForced) fpos++;
            apply(e); chosen[nch++] = idx; for (int w = 0; w < NW; w++) dead[depth + 1][w] = dead[depth][w] | comp[idx][w];
            if (kleft == 1) leaf(idx, nu, nd, c); else rec(idx + 1, kleft - 1, nu, nd, c);
            nch--; undo(e);
            if (wasForced || aborted) break;
        }
        while (nU > nU0) { --nU; Uexp[Upi[nU]] = 0; }
    }
    u64 tPA = 0, tPB = 0, tList = 0, tFilt = 0;
    void run(const short* f, int fl) {
        for (int q = 0; q < np; q++) s[q] = s0[q]; nz = 0; for (int q = 0; q < np; q++) nz += s[q] != 0;
        nch = 0; nU = 0; memset(Uexp, 0, sizeof Uexp); memset(dead[0], 0, sizeof dead[0]); forced = f; flen = fl; fpos = 0;
        Ctx c; c.ldepth = 0; c.ncur = 1; c.allmask = 0; c.chkB0 = np + 10; c.chkN = 0; rootCand.key = 0;
        if (J == 0) { rootCand.mask = 0; rootCand.nsat = SATMAX; memset(rootCand.ex, 0, 9); c.mat = true; c.lp = &rootCand; c.ln = 1; c.LO = T_dn - 1; }
        else if (ROOTLIST) { c.mat = true; c.lp = rootCands.data(); c.ln = (int)rootCands.size(); c.LO = T_dn - ceilInv((u64)L + 1); if (c.ln == 0) return; }
        else { c.mat = false; c.lp = nullptr; c.ln = 0; c.LO = T_dn - ceilInv((u64)L + 1); }
        if (N == 0 || Kmain == 0) return;
        rec(0, Kmain, 0, 0, c);
    }
};


// ---------- root list (NOTES 2.10) ----------------------------------------------------------------------------------
// All n = prod q^e (primes of the table, e <= E_q, n > L, at most NPRIMES primes) that pass the loss test 2.7 at the root:
//     sum over the big primes q of  L_q[req_q(n) - s0_q]  <=  LAM*k + surSuf[0] - T_dn + ceil(2^60 / max(n, L+1)).
// Every n of a solution is in this list (2.3 and the Claim of 2.7 with idx = 0).  Enumeration: n = a * b, a = product of a set A of
// primes of index >= nb (exponent 1), b over all exponent vectors of the primes of index < nb.  The sets A are enumerated by a
// DFS (largest prime first) pruned by lower bounds of the loss; for |A| >= 2 the cofactors b are looked up in a table indexed by
// (b mod p1, b mod p2), p1 > p2 the two largest primes of A: for every pair of affordable residues (n/p1 mod p1, n/p2 mod p2)
// the residues of b are determined.  Every (A, b) that survives the incremental tests is finally re-tested by rootTest().
static i64 rootBS = 0;
static u32 reqStateG(u128 mask, const u8* ex, int q) {
    int e = (mask >> q & 1) ? (q < 9 ? ex[q] : 1) : 0; if (!e) return 0;
    u32 m = powtab[q][e]; u32 P = Searcher::prodExcept(mask, ex, q, m); u32 u = (m - invmod(P, m)) % m; return (u32)((u64)u * powtab[q][Eq[q] - e] % modq[q]);
}
static bool rootTest(u128 mask, const u8* ex, u64 nsat) {
    if (LIDX >= np) return true;
    i64 lim = rootBS + ceilInv(max(nsat, (u64)L + 1)), t = 0;
    for (int q = LIDX; q < np; q++) { u32 m = modq[q]; u32 req = reqStateG(mask, ex, q); i64 c = Ltab[Loff[q] + (req + m - s0[q]) % m]; if (c >= LINF) return false; t += c; if (t > lim) return false; }
    return true;
}
struct RootEnum {
    // residues modulo a prime p of the A side are kept as discrete logarithms (base: a primitive root of p), so that the
    // inner loops need no division:  lg[q][x], lgp[q][j] = log of primes[j] mod p,  blog = logs of the B side
    int nb = 0, nB = 0; i64 bmax = 0, lowMin = 0;
    vector<i64> outC, minIn, sufMin, outPre; vector<int> infPre;
    vector<vector<pair<i64, u32>>> G;            // (cost, log of x = n/q mod q), ascending cost
    vector<vector<i64>> inCostL;                 // inCostL[q][log x]
    vector<vector<unsigned short>> lg, lgp;
    struct BE { u128 val, mask; u64 nsat; i64 lb; u8 ex[9]; u8 npr; };
    vector<BE> B; vector<unsigned short> blog;
    atomic<bool> stop{false}; atomic<u64> totNodes{0}, totLook{0}, totHits{0};
    static inline i64 sadd(i64 a, i64 b) { i64 x = a + b; return x >= LINF ? LINF : x; }
    static inline i64 Lc(int q, u32 R) { return (LIDX < np && q >= LIDX) ? Ltab[Loff[q] + R] : 0; }
    bool timeUp() const { return timeLimit && chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - tStart).count() >= timeLimit * 1000; }
    void init() {
        nb = min(np, 9); rootBS = LIDX < np ? LAM * (i64)Kmain + surSuf[0] - T_dn : ONE; bmax = rootBS + ceilInv((u64)L + 1);
        outC.assign(np, 0); minIn.assign(np, LINF); G.assign(np, {}); inCostL.assign(np, {}); lg.assign(np, {}); lgp.assign(np, {});
        for (int q = 0; q < np; q++) outC[q] = Lc(q, (modq[q] - s0[q]) % modq[q]);
        for (int q = nb; q < np; q++) { u32 p = primes[q];
            // primitive root and logarithm table
            u32 g = 2; for (;; g++) { u32 x = 1; u32 ord = 0; do { x = (u32)((u64)x * g % p); ord++; } while (x != 1); if (ord == p - 1) break; }
            lg[q].assign(p, 0); { u32 x = 1; for (u32 l = 0; l + 1 < p; l++) { lg[q][x] = (unsigned short)l; x = (u32)((u64)x * g % p); } }
            lgp[q].assign(np, 0); for (int j = 0; j < np; j++) if (j != q) lgp[q][j] = lg[q][primes[j] % p];
            if (Eq[q] < 1) continue; inCostL[q].assign(p, LINF);
            for (u32 x = 1; x < p; x++) { u32 ix = invmod(x, p); u32 f = (p - ix) % p; i64 c = Lc(q, (f + p - s0[q]) % p); inCostL[q][lg[q][x]] = c; if (c < LINF) { G[q].push_back({c, (u32)lg[q][x]}); if (c < minIn[q]) minIn[q] = c; } }
            sort(G[q].begin(), G[q].end()); }
        lowMin = 0; if (LIDX < np) for (int j = LIDX; j < nb; j++) lowMin = sadd(lowMin, Lmin1[j]);
        sufMin.assign(np + 1, 0); outPre.assign(np + 1, 0); infPre.assign(np + 1, 0);
        for (int j = nb; j < np; j++) { sufMin[j + 1] = sadd(sufMin[j], min(outC[j], minIn[j])); outPre[j + 1] = outC[j] >= LINF ? outPre[j] : outPre[j] + outC[j]; infPre[j + 1] = infPre[j] + (outC[j] >= LINF); }
        // B side: all exponent vectors of the primes of index < nb
        B.clear(); BE b0; b0.val = 1; b0.mask = 0; b0.nsat = 1; b0.lb = 0; memset(b0.ex, 0, 9); b0.npr = 0; vector<BE> cur(1, b0);
        for (int j = 0; j < nb; j++) { vector<BE> nx; for (auto& b : cur) for (int e = 0; e <= Eq[j]; e++) { BE c = b;
                if (e == 0) { if (LIDX < np && j >= LIDX) { if (outC[j] >= LINF) continue; c.lb += outC[j]; if (c.lb > bmax) continue; } }
                else { if (c.npr + 1 > NPRIMES) continue; c.val *= powtab[j][e]; c.nsat = satmul(c.nsat, powtab[j][e]); c.mask |= (u128)1 << j; c.ex[j] = (u8)e; c.npr++; }
                nx.push_back(c); }
            cur.swap(nx); }
        B.swap(cur); nB = B.size();
        blog.assign((size_t)max(np - nb, 0) * nB, 0);
        for (int q = nb; q < np; q++) { u32 p = primes[q]; unsigned short* m = &blog[(size_t)(q - nb) * nB]; for (int i = 0; i < nB; i++) m[i] = lg[q][(u32)(B[i].val % p)]; }
    }
    struct RTh {
        vector<int> start, items, cur; int ch[MAXP]; int k = 0; u32 r3[MAXP + 1][3]; u64 asat[MAXP + 1]; u128 amask[MAXP + 1]; i64 minInSum[MAXP + 1], lim[MAXP + 1];
        u32 ares[MAXP]; bool lazy = false; vector<Cand> out; u64 nodes = 0, look = 0, hits = 0;
    };
    void reset(RTh& t) const { t.k = 0; t.asat[0] = 1; t.amask[0] = 0; t.minInSum[0] = 0; t.lim[0] = bmax; t.out.clear(); }
    // lim[k]: upper bound of the right-hand side of the root test for every n divisible by the current a (n >= a)
    void pushPrime(RTh& t, int j) const {
        int k = t.k; u32 p = primes[j];
        for (int i = 0; i < 3 && i < k; i++) { int qi = t.ch[i]; u32 x = t.r3[k][i] + lgp[qi][j], m = primes[qi] - 1; t.r3[k + 1][i] = x >= m ? x - m : x; }
        if (k < 3) { u32 x = 0, m = p - 1; for (int i = 0; i < k; i++) { x += lgp[j][t.ch[i]]; if (x >= m) x -= m; } t.r3[k + 1][k] = x; }
        t.ch[k] = j; t.asat[k + 1] = satmul(t.asat[k], p); t.amask[k + 1] = t.amask[k] | (u128)1 << j; t.minInSum[k + 1] = t.minInSum[k] + minIn[j];
        t.lim[k + 1] = k < 3 ? rootBS + ceilInv(max(t.asat[k + 1], (u64)L + 1)) : t.lim[k]; t.k = k + 1;
    }
    void buildPair(RTh& t) const {
        int q1 = t.ch[0], q2 = t.ch[1]; u32 m2n = primes[q2] - 1; size_t sz = (size_t)(primes[q1] - 1) * m2n;
        t.start.assign(sz + 1, 0); t.items.resize(nB); const unsigned short* m1 = &blog[(size_t)(q1 - nb) * nB]; const unsigned short* m2 = &blog[(size_t)(q2 - nb) * nB];
        for (int i = 0; i < nB; i++) t.start[(size_t)m1[i] * m2n + m2[i] + 1]++;
        for (size_t x = 1; x <= sz; x++) t.start[x] += t.start[x - 1];
        t.cur.assign(t.start.begin(), t.start.end() - 1);
        for (int i = 0; i < nB; i++) t.items[t.cur[(size_t)m1[i] * m2n + m2[i]]++] = i;
    }
    void fillLazy(RTh& t) const { int k = t.k; for (int i = 3; i < k; i++) { int q = t.ch[i]; u32 m = primes[q] - 1, x = 0; for (int h = 0; h < k; h++) if (h != i) { x += lgp[q][t.ch[h]]; if (x >= m) x -= m; } t.ares[i] = x; } t.lazy = true; }
    // (A, b): the exact costs of the first `from` primes of A are already in `cost`
    void check(RTh& t, int bi, i64 cost, int from) const {
        int k = t.k; const BE& b = B[bi]; i64 restIn = t.minInSum[k]; for (int i = 0; i < from; i++) restIn -= minIn[t.ch[i]];
        i64 lowlb = max(lowMin, b.lb), lim = t.lim[k];
        for (int i = from; i < k; i++) { int q = t.ch[i]; u32 m = primes[q] - 1, aq;
            if (i < 3) aq = t.r3[k][i]; else { if (!t.lazy) fillLazy(t); aq = t.ares[i]; }
            u32 x = aq + blog[(size_t)(q - nb) * nB + bi]; if (x >= m) x -= m; i64 c = inCostL[q][x]; if (c >= LINF) return;
            restIn -= minIn[q]; cost += c; if (cost + restIn + lowlb > lim) return; }
        if (cost + lowlb > lim) return;
        Cand cd; cd.mask = t.amask[k] | b.mask; memcpy(cd.ex, b.ex, 9); cd.nsat = satmul(t.asat[k], b.nsat); cd.key = 0;
        if (cd.nsat <= (u64)L) return; if (k + b.npr > NPRIMES) return;
        if (!rootTest(cd.mask, cd.ex, cd.nsat)) return;
        t.out.push_back(cd);
    }
    // A = t.ch[0..k-1] taken as the complete set of primes of index >= nb; cfix = out-costs of all other primes of index >= nb
    void process(RTh& t, i64 cfix) const {
        int k = t.k; i64 lim = t.lim[k], lb = cfix + t.minInSum[k] + lowMin; if (lb > lim) return; t.lazy = false; i64 rem = lim - lb;
        if (k < 2) { for (int bi = 0; bi < nB; bi++) { t.hits++; check(t, bi, cfix, 0); } return; }
        int q1 = t.ch[0], q2 = t.ch[1]; u32 m1 = primes[q1] - 1, m2 = primes[q2] - 1, a1 = m1 - t.r3[k][0], a2 = m2 - t.r3[k][1];
        const int* st = t.start.data(); const int* it = t.items.data(); i64 mi1 = minIn[q1], mi2 = minIn[q2];
        if (k == 2) {
            for (auto& g1 : G[q1]) { i64 d1 = g1.first - mi1; if (d1 > rem) break; u32 b1 = g1.second + a1; if (b1 >= m1) b1 -= m1;
                for (auto& g2 : G[q2]) { i64 d2 = g2.first - mi2; if (d1 + d2 > rem) break; u32 b2 = g2.second + a2; if (b2 >= m2) b2 -= m2;
                    size_t key = (size_t)b1 * m2 + b2; t.look++; for (int z = st[key]; z < st[key + 1]; z++) { t.hits++; check(t, it[z], cfix + g1.first + g2.first, 2); } } }
            return; }
        // k >= 3: the third prime of A is tested inline
        int q3 = t.ch[2]; u32 m3 = primes[q3] - 1, a3 = t.r3[k][2]; const unsigned short* bl3 = &blog[(size_t)(q3 - nb) * nB]; const i64* ic3 = inCostL[q3].data();
        i64 slack3 = lim - cfix - (t.minInSum[k] - mi1 - mi2 - minIn[q3]) - lowMin;          // budget for the exact costs of the first three primes
        for (auto& g1 : G[q1]) { i64 d1 = g1.first - mi1; if (d1 > rem) break; u32 b1 = g1.second + a1; if (b1 >= m1) b1 -= m1;
            for (auto& g2 : G[q2]) { i64 d2 = g2.first - mi2; if (d1 + d2 > rem) break; u32 b2 = g2.second + a2; if (b2 >= m2) b2 -= m2;
                size_t key = (size_t)b1 * m2 + b2; t.look++; i64 c12 = g1.first + g2.first;
                for (int z = st[key]; z < st[key + 1]; z++) { int bi = it[z]; t.hits++; u32 x = a3 + bl3[bi]; if (x >= m3) x -= m3; i64 c3 = ic3[x]; if (c12 + c3 > slack3) continue;
                    check(t, bi, cfix + c12 + c3, 3); } } }
    }
    // all primes of index >= li are decided (k >= 2); fixedOut = out-costs of the decided primes that are not in A
    void dfs(RTh& t, int li, i64 fixedOut) {
        t.nodes++; if ((t.nodes & 0x3ffff) == 0 && (stop || timeUp())) stop = true; if (stop) return;
        if (infPre[li] == 0) process(t, fixedOut + outPre[li]);
        int k = t.k; i64 lim = t.lim[k], base = fixedOut + t.minInSum[k] + lowMin, skipped = 0;
        for (int j = li - 1; j >= nb; j--) {
            if (Eq[j] >= 1 && minIn[j] < LINF && k < NPRIMES && base + skipped + minIn[j] + sufMin[j] <= lim) { pushPrime(t, j); dfs(t, j, fixedOut + skipped); t.k = k; if (stop) return; }
            if (outC[j] >= LINF) break; skipped += outC[j]; if (base + skipped + sufMin[j] > lim) break;
        }
    }
    // task (j1, j2): the two largest primes of A are j1 > j2 (j2 = -1: A = {j1}; j1 = -1: A empty).  false = interrupted
    bool runTask(RTh& t, int j1, int j2) {
        reset(t);
        if (j1 < 0) { if (infPre[np] == 0) process(t, outPre[np]); return !stop; }
        i64 fo = 0; for (int j = np - 1; j > j1; j--) { if (outC[j] >= LINF) return true; fo += outC[j]; }
        if (Eq[j1] < 1 || minIn[j1] >= LINF || NPRIMES < 1) return true;
        pushPrime(t, j1);
        if (j2 < 0) { if (infPre[j1] == 0) process(t, fo + outPre[j1]); return !stop; }
        for (int j = j1 - 1; j > j2; j--) { if (outC[j] >= LINF) return true; fo += outC[j]; }
        if (Eq[j2] < 1 || minIn[j2] >= LINF || NPRIMES < 2) return true;
        if (fo + t.minInSum[1] + minIn[j2] + sufMin[j2] + lowMin > bmax) return true;
        pushPrime(t, j2); buildPair(t); dfs(t, j2, fo); return !stop;
    }
};
// returns true if the list is complete.  ckpt (optional): resumable file PREFIX.root
static bool buildRootList(int threads, const string& ckpt, u64 h) {
    static RootEnum R; R.init();
    vector<pair<int, int>> tasks; tasks.push_back({-1, -1});
    for (int j1 = np - 1; j1 >= R.nb; j1--) { tasks.push_back({j1, -1}); for (int j2 = j1 - 1; j2 >= R.nb; j2--) tasks.push_back({j1, j2}); }
    int nt = tasks.size(); vector<char> done(nt, 0); vector<vector<Cand>> res(nt); string rf = ckpt + ".root"; FILE* cf = nullptr; long ndone = 0;
    auto wr = [&](FILE* f, int id) { for (auto& c : res[id]) { fprintf(f, "C %d %llx %llx %llu", id, (unsigned long long)(c.mask >> 64), (unsigned long long)c.mask, (unsigned long long)c.nsat); for (int j = 0; j < 9; j++) fprintf(f, " %d", c.ex[j]); fprintf(f, "\n"); } fprintf(f, "T %d %zu\n", id, res[id].size()); };
    if (!ckpt.empty()) {
        FILE* f = fopen(rf.c_str(), "r");
        if (f) { char* line = nullptr; size_t cap = 0; ssize_t len; bool first = true; map<int, vector<Cand>> tmp;
            while ((len = getline(&line, &cap, f)) > 0) { if (line[len - 1] != '\n') break;
                if (first) { unsigned long long hh; int n2; if (sscanf(line, "H %llu %d", &hh, &n2) != 2 || hh != h || n2 != nt) { fprintf(stderr, "root checkpoint %s belongs to a different run\n", rf.c_str()); exit(1); } first = false; continue; }
                if (line[0] == 'C') { int id; unsigned long long mh, ml, ns; int e[9]; if (sscanf(line, "C %d %llx %llx %llu %d %d %d %d %d %d %d %d %d", &id, &mh, &ml, &ns, e, e + 1, e + 2, e + 3, e + 4, e + 5, e + 6, e + 7, e + 8) != 13) break;
                    Cand c; c.mask = (u128)mh << 64 | ml; c.nsat = ns; c.key = 0; for (int j = 0; j < 9; j++) c.ex[j] = (u8)e[j]; tmp[id].push_back(c); }
                else if (line[0] == 'T') { int id; unsigned long cnt; if (sscanf(line, "T %d %lu", &id, &cnt) != 2 || id < 0 || id >= nt) break; auto& v = tmp[id]; if (v.size() < cnt) break; res[id].assign(v.end() - cnt, v.end()); done[id] = 1; v.clear(); } }
            free(line); fclose(f); }
        // rewrite a clean file, then append
        string tmpf = rf + ".tmp"; f = fopen(tmpf.c_str(), "w"); fprintf(f, "H %llu %d\n", (unsigned long long)h, nt); for (int id = 0; id < nt; id++) if (done[id]) { wr(f, id); ndone++; } fclose(f); rename(tmpf.c_str(), rf.c_str());
        cf = fopen(rf.c_str(), "a");
    }
    printf("root list: %d tasks (%ld done before), B side %d cofactors, budget %lld / 2^60\n", nt, ndone, R.nB, (long long)R.bmax); fflush(stdout);
    atomic<int> next(0); mutex mu; atomic<long> ndoneA(ndone);
    auto worker = [&]() { RootEnum::RTh t;
        for (;;) { int id = next++; if (id >= nt || R.stop) break; if (done[id]) continue;
            bool ok = R.runTask(t, tasks[id].first, tasks[id].second);
            if (!ok) break;
            lock_guard<mutex> lk(mu); res[id] = t.out; done[id] = 1; ndoneA++; if (cf) { wr(cf, id); fflush(cf); } }
        R.totNodes += t.nodes; R.totLook += t.look; R.totHits += t.hits; };
    vector<thread> th; for (int i = 0; i < threads; i++) th.emplace_back(worker); for (auto& x : th) x.join(); if (cf) fclose(cf);
    bool complete = true; for (int id = 0; id < nt; id++) if (!done[id]) complete = false;
    rootCands.clear(); if (complete) for (int id = 0; id < nt; id++) for (auto& c : res[id]) rootCands.push_back(c);
    long ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - tStart).count();
    printf("root list: tasks done %ld/%d, candidates %zu, nodes=%llu lookups=%llu checks=%llu, %ld ms, complete=%d\n", (long)ndoneA, nt, rootCands.size(), (unsigned long long)R.totNodes, (unsigned long long)R.totLook, (unsigned long long)R.totHits, ms, (int)complete); fflush(stdout);
    if (!complete) return false;
    for (auto& c : rootCands) Searcher::setKey(c);
    sort(rootCands.begin(), rootCands.end(), [](const Cand& x, const Cand& y) { return x.key > y.key; });
    if (getenv("ROOTCHECK")) { // brute force over all n (at most NPRIMES primes): the list must be exactly the set of n passing rootTest
        vector<pair<u128, array<u8, 9>>> a, b; for (auto& c : rootCands) { array<u8, 9> e; memcpy(e.data(), c.ex, 9); a.push_back({c.mask, e}); }
        u64 cnt = 0; bool over = false; u8 ex[9]; memset(ex, 0, 9);
        function<void(int, u128, u64, int)> rec = [&](int q, u128 mask, u64 ns, int npr) {
            if (over) return; if (++cnt > 400000000ULL) { over = true; return; }
            if (ns > (u64)L && rootTest(mask, ex, ns)) { array<u8, 9> e; memcpy(e.data(), ex, 9); b.push_back({mask, e}); }
            if (npr >= NPRIMES) return;
            for (int j = q; j < np; j++) for (int e = 1; e <= Eq[j]; e++) { if (j < 9) ex[j] = (u8)e; rec(j + 1, mask | (u128)1 << j, satmul(ns, powtab[j][e]), npr + 1); if (j < 9) ex[j] = 0; } };
        rec(0, 0, 1, 0);
        if (over) printf("ROOTCHECK skipped (too many n)\n");
        else { sort(a.begin(), a.end()); sort(b.begin(), b.end()); if (a != b) { printf("ROOTCHECK FAILED: list %zu, brute force %zu\n", a.size(), b.size()); exit(3); } printf("ROOTCHECK ok: %zu candidates = brute force over %llu n\n", a.size(), (unsigned long long)cnt); }
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s L K J [--semi] [--target a b] [--threads T] [--split P] [--time SEC] [--ckpt PREFIX] [--cmax N] [--noprune] [--quiet]\n", argv[0]); return 1; }
    L = atoi(argv[1]); K = atoi(argv[2]); J = atoi(argv[3]); Kmain = K - J; int threads = 1, splitP = 0; string ckpt;
    for (int i = 4; i < argc; i++) { string a = argv[i];
        if (a == "--semi") SEMI = true; else if (a == "--noprune") NOPRUNE = true; else if (a == "--quiet") QUIET = true;
        else if (a == "--target") { TA = atoll(argv[++i]); TB = atoll(argv[++i]); } else if (a == "--threads") threads = atoi(argv[++i]);
        else if (a == "--split") splitP = atoi(argv[++i]); else if (a == "--time") timeLimit = atol(argv[++i]); else if (a == "--ckpt") ckpt = argv[++i];
        else if (a == "--cmax") CMAX = atoll(argv[++i]); else if (a == "--nprimes") NPRIMES = atoi(argv[++i]); else if (a == "--watch") WATCH = atoi(argv[++i]); else if (a == "--first") { FIRST_LO = atoi(argv[++i]); FIRST_HI = atoi(argv[++i]); } else if (a == "--sidecap") SIDECAP = atoll(argv[++i]); else if (a == "--noloss") NOLOSS = true; else if (a == "--mdbg") MDBG = true; else if (a == "--rootlist") ROOTLIST = true;
        else if (a == "--plant") { string sv = argv[++i]; size_t p = 0; while (p < sv.size()) { while (p < sv.size() && sv[p] == ' ') p++; if (p >= sv.size()) break; u128 x = 0; while (p < sv.size() && sv[p] != ' ') { x = x * 10 + (sv[p] - '0'); p++; } PLANT.push_back(x); } } else if (a == "--budget") BUDGETMS = atol(argv[++i]) * 1000; else if (a == "--budgetms") BUDGETMS = atol(argv[++i]); else if (a == "--budgetnodes") BUDGETNODES = atoll(argv[++i]); else if (a == "--forcesplit") FORCESPLIT = atoi(argv[++i]); else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 1; } }
    if (J < 0 || Kmain < 1 || Kmain > MAXK - 2) { fprintf(stderr, "bad K/J\n"); return 1; }
    { u64 g = __gcd(TA, TB); TA /= g; TB /= g; }
    tStart = chrono::steady_clock::now();
    { vector<char> sv(L + 1, 1); for (int p = 2; p <= L; p++) if (sv[p]) { primes.push_back(p); for (int m = 2 * p; m <= L; m += p) sv[m] = 0; } }
    np = 0; while (np < (int)primes.size() && primes[np] * 2 <= L) np++; if (np > MAXP - 2) { fprintf(stderr, "too many primes\n"); return 1; }
    T_dn = (i64)(((u128)TA << 60) / TB); T_up = (i64)((((u128)TA << 60) + TB - 1) / TB);
    if (!PLANT.empty()) { T_dn = 0; T_up = 0; for (u128 t : PLANT) { T_dn += (i64)(((u128)1 << 60) / t); T_up += (i64)((((u128)1 << 60) + t - 1) / t); } }   // directed rounding: T_dn <= target <= T_up
    i64 LO0 = T_dn - (i64)J * ceilInv((u64)L + 1);
    vector<int> vals; { vector<pair<int, int>> f; for (int t = 2; t <= L; t++) { factor(t, f); if (f.size() < 2) continue; if (SEMI && !(f.size() == 2 && f[0].second == 1 && f[1].second == 1)) continue; vals.push_back(t); } }
    int n0 = vals.size();
    { vector<i64> ub = ubTable(vals, Kmain); printf("universe: %d elements <= %d; upper bound for %d-antichain sum minus lower target = %lld / 2^60\n", n0, L, Kmain, (long long)(ub[Kmain] - LO0));
      if (getenv("UBTABLE")) { i64 c = ceilInv((u64)L + 1); i64 best = NEG; for (int m = 0; m <= Kmain; m++) { i64 v = ub[m] + (i64)(K - m) * c - T_dn; if (v > best) best = v; printf("UB m=%d ub_m-target=%lld  ub_m+(K-m)/(L+1)-target=%lld\n", m, (long long)(ub[m] - T_dn), (long long)v); }
          printf("UBTABLE K=%d: max over m <= %d of ub_m + (K-m)/(L+1) - target = %lld / 2^60 (%s)\n", K, Kmain, (long long)best, best < 0 ? "no solution with K elements, any number of large ones" : "not decisive"); return 0; }
      if (ub[Kmain] < LO0) { printf("VALUE BOUND: impossible\nRESULT solutions=0 complete=1\n"); return 0; }
      if (J > 1) { printf("VALUE BOUND: not decisive (J > 1 is not searched by this program)\nRESULT complete=0\n"); return 0; } }
    if (!NOPRUNE) { // remove elements that cannot be in any solution (value bound), to a fixed point
        bool ch = true; int rounds = 0;
        while (ch) { ch = false; rounds++; vector<int> keep;
            for (int t : vals) { vector<int> rest; for (int x : vals) if (x != t && x % t != 0 && t % x != 0) rest.push_back(x);
                vector<i64> ub = ubTable(rest, Kmain - 1); if (ub[Kmain - 1] > NEG && ub[Kmain - 1] + ceilInv(t) >= LO0) keep.push_back(t); else ch = true; }
            vals.swap(keep); }
        printf("root pruning: %d -> %d elements (%d rounds)\n", n0, (int)vals.size(), rounds);
    }
    gcache.clear();
    { // processing order: primes in [FIRST_LO, FIRST_HI] first (descending), then the larger ones (descending), then the smaller ones
      vector<int> ord; for (int q = np - 1; q >= 0; q--) if (primes[q] >= FIRST_LO && primes[q] <= FIRST_HI) ord.push_back(q);
      for (int q = np - 1; q >= 0; q--) if (primes[q] > FIRST_HI) ord.push_back(q);
      for (int q = np - 1; q >= 0; q--) if (primes[q] < FIRST_LO) ord.push_back(q);
      if (FIRST_HI < FIRST_LO || (int)ord.size() != np) { ord.clear(); for (int q = np - 1; q >= 0; q--) ord.push_back(q); }
      for (int i = 0; i < np; i++) { byRank[np - 1 - i] = ord[i]; rankOf[ord[i]] = np - 1 - i; } }
    buildUniverse(vals); buildLossTables();
    if (getenv("ELDUMP")) { printf("ELDUMP"); for (int i = 0; i < N; i++) printf(" %d", el[i].v); printf("\n"); }
    printf("loss tables: LIDX=%d (prime %d) LAM=%lld/2^60\n", LIDX, LIDX < np ? primes[LIDX] : 0, (long long)LAM);
    if (getenv("LOSSDUMP") && LIDX < np) { i64 slack0 = LAM * Kmain + surSuf[0] - LO0; printf("root Lagrangian slack = %lld (ub slack %lld)\n", (long long)slack0, (long long)(ubSuf[0][Kmain] - LO0));
        for (int q = LIDX; q < np; q++) { u32 m = modq[q]; int good = 0; for (u32 r = 0; r < m; r++) if (Ltab[Loff[q] + r] <= slack0) good++;
            printf("  q=%3d mod=%3u rank=%3d out=%8lld min=%8lld arg=%3d second=%8lld good=%d  (units of 2^-60 / 2^40)\n", primes[q], m, rankOf[q], (long long)(Ltab[Loff[q]] >> 40), (long long)(Lmin1[q] >> 40), Larg[q], (long long)(Lmin2[q] >> 40), good); } }
    if (getenv("LOSSFILE") && LIDX < np) { FILE* f = fopen(getenv("LOSSFILE"), "w"); fprintf(f, "%lld %lld %d\n", (long long)(LAM * Kmain + surSuf[0] - LO0), (long long)LAM, LIDX);
        for (int q = LIDX; q < np; q++) { fprintf(f, "%d %u %d", primes[q], modq[q], Eq[q]); for (u32 r = 0; r < modq[q]; r++) fprintf(f, " %lld", (long long)Ltab[Loff[q] + r]); fprintf(f, "\n"); } fclose(f); }
    { printf("exponent caps:"); for (int q = 0; q < np && q < 12; q++) printf(" %d^%d", primes[q], Eq[q]); printf("\n"); }
    (void)splitP;
    // ---- adaptive task tree (NOTES 2.8).  A task is a prefix p = (i_1 < ... < i_k) of element indices: "the first k elements
    // of M (in processing order) are exactly p".  A task that exceeds its budget is replaced by its children p + (i), i > i_k.
    u64 h = 1469598103934665603ULL; for (auto& e : el) { h ^= e.v; h *= 1099511628211ULL; } h ^= (u64)L * 1000003 + K * 1009 + J * 17 + (SEMI ? 7 : 0) + TA * 31 + TB * 37 + NPRIMES * 977;
    if (J != 1) ROOTLIST = false;
    if (ROOTLIST) { h ^= 0x9e3779b97f4a7c15ULL;
        if (!buildRootList(threads, ckpt, h)) { long secs = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - tStart).count(); printf("RESULT root list incomplete ms=%ld complete=0\n", secs); return 0; } }
    struct Task { vector<short> p; u64 w; };
    auto childrenOf = [&](const vector<short>& p, vector<short>& ch) { ch.clear(); if ((int)p.size() >= Kmain) return; int need = Kmain - (int)p.size();
        for (int i = p.empty() ? 0 : p.back() + 1; i + need <= N; i++) { bool ok = true; for (short j : p) if (comp[j][i >> 6] >> (i & 63) & 1) { ok = false; break; } if (ok) ch.push_back((short)i); } };
    const u64 W0 = (u64)1 << 62; u128 doneW = 0; long ndone = 0, nsplit = 0, ndoneRun = 0, nsplitRun = 0;
    vector<Task> queue_; map<vector<short>, char> mark;
    string dfile = ckpt + ".done", sfile = ckpt + ".sol"; FILE* df = nullptr;
    if (!ckpt.empty()) {
        FILE* f = fopen(dfile.c_str(), "r"); bool fresh = true;
        if (f) { char* line = nullptr; size_t cap = 0; ssize_t len; bool first = true;
            while ((len = getline(&line, &cap, f)) > 0) { if (line[len - 1] != '\n') break;        // incomplete last line: ignore
                if (first) { unsigned long long hh; if (sscanf(line, "H %llu", &hh) != 1 || hh != h) { fprintf(stderr, "checkpoint %s belongs to a different run\n", dfile.c_str()); return 1; } first = false; fresh = false; continue; }
                char ty = line[0]; if (ty != 'D' && ty != 'S') continue; vector<short> p; char* s = line + 1; char* e; for (;;) { long x = strtol(s, &e, 10); if (e == s) break; p.push_back((short)x); s = e; }
                mark[p] = ty; }
            free(line); fclose(f); }
        if (fresh) { f = fopen(dfile.c_str(), "w"); fprintf(f, "H %llu\n", (unsigned long long)h); fclose(f); }
        solFile = fopen(sfile.c_str(), "a"); df = fopen(dfile.c_str(), "a");
    }
    { // pending tasks = leaves of the split tree that are not done (children pushed in reverse: the stack pops the smallest first)
      vector<Task> st; st.push_back({vector<short>(), W0}); vector<short> ch;
      while (!st.empty()) { Task t = st.back(); st.pop_back(); auto it = mark.find(t.p);
          if (it == mark.end()) { queue_.push_back(t); continue; }
          if (it->second == 'D') { ndone++; doneW += t.w; continue; }
          nsplit++; childrenOf(t.p, ch); if (ch.empty()) { doneW += t.w; continue; }
          u64 cw = t.w / ch.size(); doneW += t.w - cw * ch.size(); for (short c : ch) { Task u; u.p = t.p; u.p.push_back(c); u.w = cw; st.push_back(u); } }
      reverse(queue_.begin(), queue_.end()); mark.clear(); }
    printf("search: L=%d K=%d J=%d target=%llu/%llu elements=%d primes=%d; tasks pending=%zu done=%ld split=%ld progress=%llu ppm\n", L, K, J, TA, TB, N, np, queue_.size(), ndone, nsplit, (unsigned long long)((doneW * 1000000) >> 62)); fflush(stdout);
    atomic<bool> wstop(false); mutex qmu; condition_variable qcv; int active = 0;
    thread watcher([&]() { long tick = 0; while (!wstop) { this_thread::sleep_for(chrono::milliseconds(100)); tick++;
        long el_ = (long)chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - tStart).count();
        if (timeLimit && el_ >= timeLimit * 1000) stopFlag = true;
        if (!WATCH || tick % (10 * WATCH)) continue; lock_guard<mutex> lk(qmu);
        u64 a = 0, b = 0, c = 0, d = 0, e = 0, f = 0, g2 = 0; string path; for (auto S : allS) { a += S->nodes; b += S->leaves; c += S->mats; d += S->matfail; e += S->matcand; f += S->tPA + S->tPB; g2 += S->tFilt; path += " ["; for (int i = 0; i < S->nch && i < 6; i++) path += to_string(el[S->chosen[i]].v) + (i + 1 < S->nch && i < 5 ? "," : ""); path += "]"; }
        fprintf(stderr, "[watch %lds] done=%ld split=%ld pending=%zu ppm=%llu nodes=%llu leaves=%llu mats=%llu matfail=%llu matcand=%llu parts=%llu filt=%llu sol=%ld%s\n", el_ / 1000, ndone, nsplit, queue_.size(), (unsigned long long)((doneW * 1000000) >> 62), a, b, c, d, e, f, g2, (long)gSol, path.c_str()); } });
    atomic<u64> tn(0), tl(0), tm(0), tc(0), tp(0);
    auto worker = [&]() { Searcher* S = new Searcher(); { lock_guard<mutex> lk(qmu); allS.push_back(S); } vector<short> ch;
        for (;;) { Task t;
            { unique_lock<mutex> lk(qmu); while (queue_.empty() && active > 0 && !stopFlag) qcv.wait_for(lk, chrono::milliseconds(20)); if (stopFlag || queue_.empty()) break; t = queue_.back(); queue_.pop_back(); active++; }
            bool canSplit = (int)t.p.size() < Kmain; S->aborted = false; S->solbuf.clear();
            if (canSplit && (int)t.p.size() < FORCESPLIT) S->aborted = true;
            else { S->hasDeadline = canSplit && BUDGETMS > 0; if (S->hasDeadline) S->deadline = chrono::steady_clock::now() + chrono::milliseconds(BUDGETMS); S->nodeBudget = canSplit ? BUDGETNODES : 0; S->nodes0 = S->nodes; S->run(t.p.data(), t.p.size()); }
            { lock_guard<mutex> lk(qmu); active--;
              if (S->aborted && (stopFlag || !canSplit)) { queue_.push_back(t); qcv.notify_all(); break; }       // global stop: the task stays pending
              string line; for (short x : t.p) line += " " + to_string(x);
              if (S->aborted) { childrenOf(t.p, ch); nsplit++; nsplitRun++; if (df) { fprintf(df, "S%s\n", line.c_str()); fflush(df); }
                  if (ch.empty()) doneW += t.w; else { u64 cw = t.w / ch.size(); doneW += t.w - cw * ch.size(); for (int i = (int)ch.size() - 1; i >= 0; i--) { Task u; u.p = t.p; u.p.push_back(ch[i]); u.w = cw; queue_.push_back(u); } } }
              else { for (auto& sl : S->solbuf) { gSol++; if (!QUIET) printf("%s\n", sl.c_str()); if (solFile) fprintf(solFile, "%s\n", sl.c_str()); } if (!S->solbuf.empty()) { fflush(stdout); if (solFile) fflush(solFile); }
                  if (df) { fprintf(df, "D%s\n", line.c_str()); fflush(df); } ndone++; ndoneRun++; doneW += t.w; }
              qcv.notify_all(); } }
        { lock_guard<mutex> lk(qmu); tn += S->nodes; tl += S->leaves; tm += S->mats; tc += S->matcand; tp += S->tPA + S->tPB; allS.erase(find(allS.begin(), allS.end(), S)); } delete S; };
    vector<thread> th; for (int i = 0; i < threads; i++) th.emplace_back(worker); for (auto& t : th) t.join(); wstop = true; watcher.join();
    long secs = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - tStart).count();
    printf("RESULT tasks_done=%ld split=%ld pending=%zu (this run: done=%ld split=%ld) progress_ppm=%llu solutions_this_run=%ld nodes=%llu leaves=%llu mats=%llu matcand=%llu parts=%llu ms=%ld complete=%d\n", ndone, nsplit, queue_.size(), ndoneRun, nsplitRun, (unsigned long long)((doneW * 1000000) >> 62), (long)gSol, (u64)tn, (u64)tl, (u64)tm, (u64)tc, (u64)tp, secs, (int)queue_.empty());
    return 0;
}
