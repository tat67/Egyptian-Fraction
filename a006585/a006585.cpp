// a006585.cpp -- exact count of the solutions of
//
//        1 = 1/x_1 + 1/x_2 + ... + 1/x_n ,      0 < x_1 < x_2 < ... < x_n          (OEIS A006585)
//
// Exhaustive depth-first search on exact rationals.  There is no floating point in any
// decision or count (doubles are used only to print timings).
// See README.md for the mathematics behind every bound used here.
//
// Build:   g++ -O3 -march=native -std=c++17 -pthread -o a006585 a006585.cpp
// Usage:   a006585 N [options]          (run "a006585" without arguments for the list)

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cinttypes>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
#include <time.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t u8;

[[noreturn]] static void die(const char* fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fprintf(stderr, "FATAL: ");
    vfprintf(stderr, fmt, ap);
    fprintf(stderr, "\n");
    va_end(ap);
    exit(2);
}

static std::string str128(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v) { s.push_back(char('0' + (int)(v % 10))); v /= 10; }
    std::reverse(s.begin(), s.end());
    return s;
}

static double wall_now() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
static double thread_cpu_now() {
    struct timespec ts;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

// ------------------------------------------------------------------------------------------
// Factorisation of the terms x_i.  Terms below SPF_LIM use a smallest-prime-factor table,
// larger ones are factored by trial division with the primes below SPF_LIM (complete for
// x < SPF_LIM^2); anything larger is refused loudly.
// ------------------------------------------------------------------------------------------
static u32 SPF_LIM = 1u << 24;
static u32* spf = nullptr;
static std::vector<u32> primes;

static void init_spf() {
    spf = new u32[SPF_LIM]();
    for (u32 i = 2; i < SPF_LIM; i++) {
        if (spf[i] == 0) { spf[i] = i; primes.push_back(i); }
        for (size_t j = 0; j < primes.size(); j++) {
            u32 p = primes[j];
            if (p > spf[i] || (u64)p * i >= SPF_LIM) break;
            spf[p * i] = p;
        }
    }
}

#define MAXPF 40
struct Fac {            // prime factorisation, primes strictly increasing
    int n;
    u64 p[MAXPF];
    u8 e[MAXPF];
};

static inline void factor_term(u64 x, Fac& f) {
    f.n = 0;
    if (x < SPF_LIM) {
        while (x > 1) {
            u32 p = spf[x];
            int e = 0;
            do { x /= p; e++; } while (x > 1 && spf[x] == p);
            f.p[f.n] = p; f.e[f.n] = (u8)e; f.n++;
        }
        return;
    }
    if (x >= (u64)SPF_LIM * SPF_LIM) die("term %" PRIu64 " is too large to factor (raise --spf)", x);
    for (size_t j = 0; j < primes.size(); j++) {
        u64 p = primes[j];
        if (p * p > x) break;
        if (x % p == 0) {
            int e = 0;
            do { x /= p; e++; } while (x % p == 0);
            f.p[f.n] = p; f.e[f.n] = (u8)e; f.n++;
            if (x < SPF_LIM) {
                while (x > 1) {
                    u32 q = spf[x];
                    int e2 = 0;
                    do { x /= q; e2++; } while (x > 1 && spf[x] == q);
                    f.p[f.n] = q; f.e[f.n] = (u8)e2; f.n++;
                }
                return;
            }
        }
    }
    if (x > 1) { f.p[f.n] = x; f.e[f.n] = 1; f.n++; }
}

// ------------------------------------------------------------------------------------------
// Block sieve: complete factorisation of every integer in [x0, x0+len), for terms beyond the
// table.  Every prime <= sqrt(x0+len) is divided out of each of its multiples (exact division
// by multiplication with the inverse mod 2^64); what remains is 1 or a prime.
// ------------------------------------------------------------------------------------------
static std::vector<u64> prime_inv, prime_lim;        // inverse mod 2^64 and floor((2^64-1)/p)
static void init_prime_inv() {
    prime_inv.resize(primes.size());
    prime_lim.resize(primes.size());
    for (size_t i = 0; i < primes.size(); i++) {
        u64 p = primes[i], inv = p;                  // Newton iteration, p odd (index 0 unused)
        for (int k = 0; k < 6; k++) inv *= 2 - p * inv;
        prime_inv[i] = inv;
        prime_lim[i] = ~(u64)0 / p;
    }
}
struct BlockSieve {
    static const int SLOTS = 14;
    static const u32 LEN = 1u << 16;
    std::vector<u64> rem;                             // cofactor
    std::vector<u32> pr;                              // SLOTS primes per entry
    std::vector<u8> ex, cnt;
    std::vector<u32> off;                             // per prime: offset of its next multiple
    u64 base = 0, top = 0;                            // sieved block is [base, top)
    size_t np = 0;                                    // primes in use
    u64 cover = 0;                                    // primes[0..np) are all primes <= cover
    void start(u64 x0, u64 xmax) {                    // prepare for blocks from x0 up to xmax
        if (rem.empty()) { rem.resize(LEN); pr.resize((size_t)LEN * SLOTS); ex.resize((size_t)LEN * SLOTS); cnt.resize(LEN); }
        np = 0;
        while (np < primes.size() && (u64)primes[np] * primes[np] <= xmax) np++;
        if (np == primes.size() && (u64)SPF_LIM * SPF_LIM <= xmax) die("term %" PRIu64 " is too large to factor (raise --spf)", xmax);
        off.resize(np);
        for (size_t i = 0; i < np; i++) {
            u64 p = primes[i], r = x0 % p;
            u64 o = r ? p - r : 0;
            off[i] = (u32)std::min<u64>(o, 0xffffffffu);
        }
        base = top = x0;
    }
    void next_block() {                               // sieve [top, top+LEN)
        base = top;
        top = base + LEN;
        for (u32 i = 0; i < LEN; i++) { rem[i] = base + i; cnt[i] = 0; }
        {                                             // p = 2
            u32 o = off[0];
            for (; o < LEN; o += 2) {
                u64 v = rem[o];
                int e = __builtin_ctzll(v);
                rem[o] = v >> e;
                pr[(size_t)o * SLOTS] = 2; ex[(size_t)o * SLOTS] = (u8)e; cnt[o] = 1;
            }
            off[0] = o - LEN;
        }
        for (size_t i = 1; i < np; i++) {
            u32 o = off[i];
            if (o >= LEN) { off[i] = o - LEN; continue; }
            u32 p = primes[i];
            u64 inv = prime_inv[i], lim = prime_lim[i];
            for (; o < LEN; o += p) {
                u64 v = rem[o] * inv;                 // exact: p | rem[o]
                int e = 1;
                for (;;) { u64 w = v * inv; if (w > lim) break; v = w; e++; }
                rem[o] = v;
                int c = cnt[o];
                if (c >= SLOTS) die("block sieve: too many prime factors");
                pr[(size_t)o * SLOTS + c] = p; ex[(size_t)o * SLOTS + c] = (u8)e; cnt[o] = (u8)(c + 1);
            }
            off[i] = o - LEN;
        }
    }
    inline void get(u64 x, Fac& f) const {
        size_t o = (size_t)(x - base);
        int c = cnt[o];
        for (int k = 0; k < c; k++) { f.p[k] = pr[o * SLOTS + k]; f.e[k] = ex[o * SLOTS + k]; }
        if (rem[o] > 1) { f.p[c] = rem[o]; f.e[c] = 1; c++; }
        f.n = c;
    }
};

// ------------------------------------------------------------------------------------------
// Per-thread state
// ------------------------------------------------------------------------------------------
struct Ctx {
    int n = 0;
    u64 count = 0;
    u64 hot = 0;          // nodes with two terms left (calls of solve2)
    u64 fastp = 0;        // ... handled by the "large numerator" path
    u64 genp = 0;         // ... handled by the general divisor path
    u64 divtests = 0;     // divisors examined
    u64 pruned = 0;       // ... rejected by the size tests alone
    u64 level[20] = {0};  // level[d] = number of prefixes of length d visited
    u64 pre[20] = {0};
    FILE* dump = nullptr;
    std::vector<u64> b64;
    std::vector<u128> b128;
    std::vector<u64> resL, resR;      // residues of the two halves (solve2m)
    std::vector<u32> head, nxt;       // hash chains over resL
    std::vector<u64> bitmap;          // one bit per residue of resL
    u64 mitm = 0;                     // nodes handled by solve2m
    u64 quad = 0;                     // nodes handled by solve2q
    int rk = 0;                       // job restriction: with rk terms left the next term is
    u64 range_lo = 0, range_hi = 0;   // limited to [range_lo, range_hi]
    u64 matches = 0;                  // residue matches examined by solve2m
    BlockSieve bs;
};
template <class T> static inline std::vector<T>& buf(Ctx& c);
template <> inline std::vector<u64>& buf<u64>(Ctx& c) { return c.b64; }
template <> inline std::vector<u128>& buf<u128>(Ctx& c) { return c.b128; }

static void dump_solution(Ctx& c, u128 y, u128 z) {
    for (int i = 0; i < c.n - 2; i++) fprintf(c.dump, "%" PRIu64 " ", c.pre[i]);
    fprintf(c.dump, "%s %s\n", str128(y).c_str(), str128(z).c_str());
}

// ------------------------------------------------------------------------------------------
// advance: remainder p/q (lowest terms, factorisation fq), next term x (factorisation fx),
// D = p*x - q > 0.  Returns the new remainder P/Q = D/(q*x) in lowest terms together with the
// factorisation of Q.  Everything is derived from prime exponents (README, "Reducing the
// remainder"); with -DCHECK the result is compared with a plain gcd computation.
// ------------------------------------------------------------------------------------------
template <class T>
static inline void advance(T q, const Fac& fq, const Fac& fx, T D, T& P, T& Q, Fac& fQ) {
    int i = 0, j = 0, n = 0;
    P = D;
    Q = q;
    while (i < fq.n || j < fx.n) {
        if (j == fx.n || (i < fq.n && fq.p[i] < fx.p[j])) {          // prime of q only
            fQ.p[n] = fq.p[i]; fQ.e[n] = fq.e[i]; n++; i++;
        } else if (i == fq.n || fx.p[j] < fq.p[i]) {                 // prime of x only
            u64 pi = fx.p[j];
            for (int t = 0; t < fx.e[j]; t++) Q *= pi;
            fQ.p[n] = pi; fQ.e[n] = fx.e[j]; n++; j++;
        } else {                                                     // common prime
            u64 pi = fq.p[i];
            int eq = fq.e[i], ex = fx.e[j], e;
            if (ex > eq) {
                for (int t = eq; t < ex; t++) Q *= pi;
                for (int t = 0; t < eq; t++) P /= pi;
                e = ex;
            } else if (ex < eq) {
                for (int t = 0; t < ex; t++) P /= pi;
                e = eq;
            } else {
                int t = 0;
                while (t < 2 * eq && P % pi == 0) { P /= pi; t++; }
                for (int s = eq; s < t; s++) Q /= pi;
                e = 2 * eq - t;
            }
            if (e > 0) { fQ.p[n] = pi; fQ.e[n] = (u8)e; n++; }
            i++; j++;
        }
    }
    fQ.n = n;
}

// b mod P (integer arithmetic only).
template <class T> static inline T modT(T b, T P);
template <> inline u64 modT<u64>(u64 b, u64 P) { return b % P; }
template <> inline u128 modT<u128>(u128 b, u128 P) {
    if ((b >> 64) == 0 && (P >> 64) == 0) return (u64)b % (u64)P;
    return b % P;
}
template <class T> static inline T gcdT(T a, T b) {
    while (b) { T t = a % b; a = b; b = t; }
    return a;
}

// ------------------------------------------------------------------------------------------
// solve2: number of pairs  x < y < z  with 1/y + 1/z = P/Q,  gcd(P,Q) = 1,  f = factorisation
// of Q.  (README, "The last two terms".)
//
// The solutions correspond one to one to the pairs (a,b) of coprime divisors of Q with a < b
// and a + b == 0 (mod P):   y = c*Q/b,  z = c*Q/a,  c = (a+b)/P.   Note a*b | Q, so a*b <= Q.
//
// Method 1 (b-loop): for every divisor b of Q with b > P/2 the admissible a are
//     a == -b (mod P),   a <= min(b-1, Q/b),   a | Q/b,   gcd(a,b) = 1.
//   If P^2 > 2Q there is at most one candidate a per b.
// Method 2 (d-loop): every divisor d = Q*a/b < Q of Q^2 with d == -Q (mod P).
// Both are complete; the cheaper one is chosen from the number of candidates.
// ------------------------------------------------------------------------------------------
template <class T>
static u64 solve2(Ctx& c, T P, T Q, const Fac& f, T x) {
    u64 cnt = 0;
    c.hot++;
    // --- exact size tests (no divisors needed) ---------------------------------------------
    // y > x and y < 2Q/P.
    T Px;
    if (__builtin_mul_overflow(P, x, &Px) || Px >= 2 * Q) { c.pruned++; return 0; }
    if (Px > Q) {
        // E = P*x - Q > 0.  y > x  <=>  a*Q > b*E.  With a < b and a + b >= P this gives
        // a > E/x, hence b > a >= amin := floor(E/x) + 1 and a*b >= amin*(amin+1) must be <= Q.
        T E = Px - Q;
        T amin = E / x + 1;
        T am2;
        if (__builtin_mul_overflow(amin, amin + 1, &am2) || am2 > Q) { c.pruned++; return 0; }
        // Also b > P/2 and a > b*E/Q, so a*b > (P/2)^2 * E/Q, i.e. E < (2Q/P)^2 is necessary.
        T t = (2 * Q) / P + 1, t2;
        if (!__builtin_mul_overflow(t, t, &t2) && E >= t2) { c.pruned++; return 0; }
    }
    std::vector<T>& dv = buf<T>(c);
    // --- all divisors of Q in mixed-radix order: dv[N-1-k] = Q / dv[k] ---------------------
    dv.clear();
    dv.push_back(1);
    u64 npairs = 1;                                   // number of ordered coprime pairs (a,b)
    for (int i = 0; i < f.n; i++) {
        size_t cur = dv.size();
        T pw = 1;
        for (int t = 0; t < f.e[i]; t++) {
            pw *= (T)f.p[i];
            for (size_t k = 0; k < cur; k++) dv.push_back(dv[k] * pw);
        }
        npairs *= 2 * f.e[i] + 1;
    }
    size_t N = dv.size();
    bool method1;
    if (P == 1) method1 = false;
    else if (P > (2 * Q) / P) method1 = true;         // P^2 > 2Q: one candidate per b
    else {
        // candidates of method 1:  sum over b of (1 + min(b, Q/b)/P)  <=  N + 2*S/P,
        // S = sum of the divisors b <= Q/b.
        T S = 0;
        for (size_t k = 0; k < N; k++) if (dv[k] <= dv[N - 1 - k]) S += dv[k];
        method1 = (u64)N + (u64)std::min<T>(2 * (S / P), (T)1 << 40) <= npairs / 2;
    }
    if (method1) {
        c.fastp++;
        c.divtests += N;
        for (size_t k = 0; k < N; k++) {
            T b = dv[k];
            if (2 * b <= P) continue;                 // a < b and a + b >= P
            T cof = dv[N - 1 - k];                    // Q / b
            T lim = b - 1 < cof ? b - 1 : cof;
            T a = P - modT<T>(b, P);                  // b % P != 0 because gcd(b,P) = 1 < P
            for (; a <= lim; a += P) {
                c.divtests++;
                if (cof % a != 0) continue;
                if (gcdT<T>(a, b) != 1) continue;     // (a,b) and (ta,tb) give the same (y,z)
                T cc = (a + b) / P;
                T y = cc * cof;
                if (y <= x) continue;
                cnt++;
                if (c.dump) dump_solution(c, (u128)y, (u128)cc * (u128)(Q / a));
            }
        }
        return cnt;
    }
    // Method 2: divisors d of Q^2 with d < Q, d == -Q (mod P), y = (Q+d)/P > x.
    c.genp++;
    dv.clear();
    if (Q > 1) dv.push_back(1);
    for (int i = 0; i < f.n; i++) {
        size_t cur = dv.size();
        T pi = (T)f.p[i], pw = 1;
        for (int t = 0; t < 2 * f.e[i]; t++) {
            if (pw > (Q - 1) / pi) break;
            pw *= pi;
            for (size_t k = 0; k < cur; k++) {
                T v;
                if (!__builtin_mul_overflow(dv[k], pw, &v) && v < Q) dv.push_back(v);
            }
        }
    }
    c.divtests += dv.size();
    T dlo = Px >= Q ? Px - Q + 1 : 1;                       // y > x  <=>  d > P*x - Q
    for (size_t k = 0; k < dv.size(); k++) {
        T d = dv[k];
        if (d < dlo) continue;
        if ((Q + d) % P != 0) continue;
        cnt++;
        if (c.dump) {
            u128 Q2;
            if (__builtin_mul_overflow((u128)Q, (u128)Q, &Q2)) die("--dump: Q^2 overflows 128 bits");
            dump_solution(c, (u128)((Q + d) / P), ((u128)Q + Q2 / (u128)d) / (u128)P);
        }
    }
    return cnt;
}

// ------------------------------------------------------------------------------------------
// solve2m: the same count as solve2, by "meet in the middle" on the prime factors of Q.
// (README, "The last two terms", method 3.)
//
// Solutions <-> divisors d of Q^2 with d < Q and Q + d == 0 (mod P);  y = (Q+d)/P.
// Split the primes of Q into two groups, Q = Q1*Q2 (coprime).  Every divisor of Q^2 is uniquely
// d = d1 * (Q2^2/d2) with d1 | Q1^2, d2 | Q2^2, and because Q is invertible modulo P
//       Q + d == 0 (mod P)   <=>   Q2*d1 + Q1*d2 == 0 (mod P).
// So the residues  L = { Q2*d1 mod P }  are put into a hash table and every residue of
// R = { Q1*d2 mod P }  is looked up as  P - r.  Only for the (rare) matches the pair (a,b) with
// d = Q*a/b is built from the exponents and the conditions a < b (d < Q) and y > x are tested
// exactly.  Cost: tau(Q1^2) + tau(Q2^2) modular multiplications instead of tau(Q) or tau(Q^2)/2
// candidates, independent of the size of P.
//
// Only half of the work is needed on the R side: d -> Q^2/d maps solutions of the congruence
// to solutions and swaps a and b, so for one chosen prime of the R group only the exponents
// t <= e are generated; a match with t < e stands for the pair {d, Q^2/d} (take the member
// with a < b), a match with t = e is kept only if a < b.
//
// Modular arithmetic: all residues are below P < 2^62; a block of residues is multiplied by a
// fixed residue w with Shoup's method (one precomputed quotient floor(w*2^64/P) per multiplier,
// then two multiplications and one conditional subtraction per element).  Integers only.
// ------------------------------------------------------------------------------------------
static inline u64 shoup_pre(u64 w, u64 P) {           // floor(w * 2^64 / P),  w < P
#if defined(__x86_64__)
    u64 q, r;
    __asm__("divq %[d]" : "=a"(q), "=d"(r) : "a"((u64)0), "d"(w), [d] "r"(P) : "cc");
    return q;
#else
    return (u64)(((u128)w << 64) / P);
#endif
}
// x*w mod P  for w < P < 2^63 and wp = shoup_pre(w, P):  with q = floor(x*wp/2^64) one has
// 0 <= x*w - q*P < 2P, so a single conditional subtraction gives the residue.
static inline u64 shoup_mul(u64 x, u64 w, u64 wp, u64 P) {
    u64 q = (u64)(((u128)x * wp) >> 64);
    u64 r = x * w - q * P;
    return r >= P ? r - P : r;
}

template <class T>
static u64 solve2m(Ctx& c, T P, T Q, const Fac& f, T x) {
    c.hot++;
    // --- exact size tests (as in solve2) ----------------------------------------------------
    T Px;
    if (__builtin_mul_overflow(P, x, &Px) || Px >= 2 * Q) { c.pruned++; return 0; }
    if (Px > Q) {
        T E = Px - Q;
        T amin = E / x + 1;
        T am2;
        if (__builtin_mul_overflow(amin, amin + 1, &am2) || am2 > Q) { c.pruned++; return 0; }
        T t = (2 * Q) / P + 1, t2;
        if (!__builtin_mul_overflow(t, t, &t2) && E >= t2) { c.pruned++; return 0; }
    }
    if (P < 2 || (P >> 62) != 0) die("solve2m: numerator out of range");   // residues must be nonzero
    c.mitm++;
    const u64 Pm = (u64)P;
    // --- split the primes: greedy balance of the numbers of divisors prod(2e+1) --------------
    int side[MAXPF];
    u64 pres[MAXPF], ppre[MAXPF];                     // prime mod P and its Shoup quotient
    u64 sz[2] = {1, 1};
    u64 base[2] = {1, 1};                             // base[s] = product of the prime powers of the other side
    for (int i = 0; i < f.n; i++) {
        int sd = sz[0] <= sz[1] ? 0 : 1;
        side[i] = sd;
        sz[sd] *= 2 * f.e[i] + 1;
        u64 r = f.p[i] < Pm ? f.p[i] : f.p[i] % Pm;
        u64 rp = shoup_pre(r, Pm);
        pres[i] = r;
        ppre[i] = rp;
        u64 bb = base[1 - sd];
        for (int t = 0; t < f.e[i]; t++) bb = shoup_mul(bb, r, rp, Pm);
        base[1 - sd] = bb;
    }
    if (sz[0] > ((u64)1 << 30) || sz[1] > ((u64)1 << 30)) die("solve2m: too many divisors");
    // group 0 = hashed side (the smaller one), group 1 = probing side
    const int hs = sz[0] <= sz[1] ? 0 : 1;
    // the prime of the probing side with the largest exponent is generated last, exponents 0..e only
    int des = -1;
    for (int i = 0; i < f.n; i++)
        if (side[i] != hs && (des < 0 || f.e[i] > f.e[des])) des = i;
    std::vector<u64>* res[2] = {&c.resL, &c.resR};
    int idx[2][MAXPF], m[2] = {0, 0};                 // primes of each group, in generation order
    size_t cnt_el[2];
    size_t des_stride = 0;                            // index >= des_stride*e  <=>  exponent of des is e
    for (int g = 0; g < 2; g++) {
        int sd = g == 0 ? hs : 1 - hs;
        std::vector<u64>& out = *res[g];
        if (out.size() < sz[sd]) out.resize(sz[sd]);
        u64* o = out.data();
        o[0] = base[sd];
        size_t cur = 1;
        for (int pass = 0; pass < 2; pass++) {
            for (int i = 0; i < f.n; i++) {
                if (side[i] != sd) continue;
                bool isdes = (g == 1 && i == des);
                if (isdes != (pass == 1)) continue;
                idx[g][m[g]++] = i;
                int E2 = isdes ? f.e[i] : 2 * f.e[i];
                if (isdes) des_stride = cur;
                u64 pw = pres[i], pwp = ppre[i];
                for (int t = 1; t <= E2; t++) {
                    u64* dst = o + (size_t)t * cur;
                    for (size_t k = 0; k < cur; k++) dst[k] = shoup_mul(o[k], pw, pwp, Pm);
                    if (t < E2) {
                        pw = shoup_mul(pw, pres[i], ppre[i], Pm);
                        pwp = shoup_pre(pw, Pm);
                    }
                }
                cur *= E2 + 1;
            }
        }
        cnt_el[g] = cur;
    }
    const size_t nL = cnt_el[0], nR = cnt_el[1];
    const u64* rl = c.resL.data();
    const u64* rr = c.resR.data();
    // --- blocked Bloom filter of the hashed side: three bits in one 64-bit word per residue.
    //     A hit (a match, or a false positive with probability ~1e-4) is resolved exactly with
    //     hash chains, which are built only when the first hit occurs. ---------------------------
    int wb = 4;
    while (((size_t)1 << wb) < 2 * nL) wb++;
    const size_t BW = (size_t)1 << wb;
    if (c.bitmap.size() < BW) c.bitmap.resize(BW);
    u64* bm = c.bitmap.data();
    memset(bm, 0, BW * sizeof(u64));
    const int bsh = 64 - wb;
    for (size_t i = 0; i < nL; i++) {
        u64 h = rl[i] * 0x9E3779B97F4A7C15ull;
        bm[h >> bsh] |= ((u64)1 << (h & 63)) | ((u64)1 << ((h >> 6) & 63)) | ((u64)1 << ((h >> 12) & 63));
    }
    // --- look up the other side ----------------------------------------------------------------
    u64 cnt = 0;
    bool chains = false;
    u32* head = nullptr;
    u32* nxt = nullptr;
    int sh = 0;
    const int edes = des >= 0 ? f.e[des] : 0;
    const size_t jmid = des >= 0 ? des_stride * (size_t)edes : 0;   // j >= jmid: exponent of des equals e
    for (size_t j = 0; j < nR; j++) {
        u64 want = Pm - rr[j];                        // rr[j] != 0 because gcd(Q,P) = 1 < P
        u64 hw = want * 0x9E3779B97F4A7C15ull;
        u64 msk = ((u64)1 << (hw & 63)) | ((u64)1 << ((hw >> 6) & 63)) | ((u64)1 << ((hw >> 12) & 63));
        if ((bm[hw >> bsh] & msk) != msk) continue;
        if (!chains) {
            int hb = 6;
            while (((size_t)1 << hb) < 2 * nL) hb++;
            const size_t H = (size_t)1 << hb;
            if (c.head.size() < H) c.head.resize(H);
            if (c.nxt.size() < nL) c.nxt.resize(nL);
            head = c.head.data();
            nxt = c.nxt.data();
            memset(head, 0xff, H * sizeof(u32));
            sh = 64 - hb;
            for (size_t i = 0; i < nL; i++) {
                size_t h = (size_t)((rl[i] * 0x9E3779B97F4A7C15ull) >> sh);
                nxt[i] = head[h];
                head[h] = (u32)i;
            }
            chains = true;
        }
        size_t h = (size_t)((want * 0x9E3779B97F4A7C15ull) >> sh);
        for (u32 i = head[h]; i != 0xffffffffu; i = nxt[i]) {
            if (rl[i] != want) continue;
            c.matches++;
            // exponents: group 0 holds d1 (exponent t), group 1 holds d2 (d has exponent 2e-t);
            // d = Q*a/b, so the exponent of d minus e goes to a (if > 0) or to b (if < 0).
            T a = 1, b = 1;
            for (int g = 0; g < 2; g++) {
                size_t r = g == 0 ? (size_t)i : j;
                for (int k = 0; k < m[g]; k++) {
                    int pi = idx[g][k];
                    int e = f.e[pi];
                    int t = (int)(r % (size_t)(2 * e + 1));
                    r /= (size_t)(2 * e + 1);
                    int dlt = g == 0 ? t - e : e - t;
                    T pp = (T)f.p[pi];
                    for (; dlt > 0; dlt--) a *= pp;
                    for (; dlt < 0; dlt++) b *= pp;
                }
            }
            if (des >= 0 && j < jmid) {               // stands for {d, Q^2/d}: take the one with d < Q
                if (a > b) { T tmp = a; a = b; b = tmp; }
            } else if (a >= b)
                continue;                             // d < Q
            T sum = a + b;
            if (sum % P != 0) die("solve2m: internal error (residue match without divisibility)");
            T cc = sum / P;
            T y = cc * (Q / b);                       // <= 2Q/P, no overflow
            if (y <= x) continue;
            cnt++;
            if (c.dump) {
                u128 z;
                if (__builtin_mul_overflow((u128)cc, (u128)(Q / a), &z)) die("--dump: last term overflows 128 bits");
                dump_solution(c, (u128)y, z);
            }
        }
    }
    return cnt;
}

// ------------------------------------------------------------------------------------------
// solve2q: two-term nodes in the "upper half", E = P*x - Q > 0 (the previous term x is already
// larger than Q/P, i.e. 1/x is less than the remainder).  (README, "The last two terms", method 4.)
//
// Write a solution as a pair (a,b): a < b coprime, a*b*e = Q, a + b = c*P, y = c*Q/b.  Then
//     y > x          =>  b < c*Q/x  =>  a = c*P - b > c*E/x,
//     b > a          =>  b > c*P/2,
//     Q = e*a*b      =>  c^2 * e < K := 2*Q*x / (E*P).
// So only the few pairs (c,e), e | Q, with c^2*e < K can occur, and for each of them a and b are
// the roots of  t^2 - c*P*t + Q/e = 0:  the discriminant (c*P)^2 - 4*Q/e must be a square.
// Every solution belongs to exactly one pair (c,e), so no solution is counted twice.
// K is bounded from above by integers (Kup); if it is too large the caller uses solve2m.
// ------------------------------------------------------------------------------------------
static u64 g_sq64 = 0;                // squares modulo 64
static bool g_sq255[255], g_sq257[257];
static u128 g_inv128[1024];           // inverse of odd d modulo 2^128
static void init_squares() {
    for (u64 t = 0; t < 64; t++) g_sq64 |= (u64)1 << (t * t % 64);
    for (u64 t = 0; t < 255; t++) g_sq255[t * t % 255] = true;
    for (u64 t = 0; t < 257; t++) g_sq257[t * t % 257] = true;
    for (u64 d = 1; d < 1024; d += 2) {
        u128 inv = d;                                 // correct to 3 bits; Newton doubles them
        for (int k = 0; k < 7; k++) inv *= (u128)2 - (u128)d * inv;
        if (inv * (u128)d != 1) die("inverse table");
        g_inv128[d] = inv;
    }
}
// v / d for d < 1024 dividing v exactly
static inline u64 exact_div(u64 v, u64 d) { return v / d; }
static inline u128 exact_div(u128 v, u64 d) {
    int tz = __builtin_ctzll(d);
    return (v >> tz) * g_inv128[d >> tz];
}
static inline bool maybe_square(u128 v) {             // false => v is certainly not a square
    if (!((g_sq64 >> ((u64)v & 63)) & 1)) return false;
    u64 lo = (u64)v, hi = (u64)(v >> 64);
    u64 r = lo + hi;                                  // v modulo 2^64-1 = 3*5*17*257*...
    if (r < lo) r++;
    return g_sq255[r % 255] && g_sq257[r % 257];
}
static inline u64 isqrt_u128(u128 v) {                // floor(sqrt(v)), v < 2^126 (Newton, integers)
    if (v == 0) return 0;
    int bits = (v >> 64) ? 128 - __builtin_clzll((u64)(v >> 64)) : 64 - __builtin_clzll((u64)v);
    u128 r = (u128)1 << ((bits + 1) / 2);             // r >= sqrt(v)
    for (;;) {
        u128 nr = (r + v / r) >> 1;
        if (nr >= r) return (u64)r;
        r = nr;
    }
}

static u64 g_kmax = 64;               // --kmax: solve2q is used when the bound Kup is at most this (0: never)

// Preconditions: gcd(P,Q) = 1, P < 2^56, Q < Px = P*x < 2Q.  Returns false if K is too large.
template <class T>
static inline bool solve2q(Ctx& c, T P, T Q, const Fac& f, T x, T Px, u64& out) {
    T E = Px - Q;
    if ((x >> 48) != 0) return false;
    // upper bound for 2Q/E from the leading 62 bits:  2Q/E < t1 + 1
    u128 Q2 = (u128)Q << 1;
    int sh = (Q2 >> 62) ? 66 - ((Q2 >> 64) ? __builtin_clzll((u64)(Q2 >> 64)) : 64 + __builtin_clzll((u64)Q2)) : 0;
    u64 den = (u64)((u128)E >> sh);
    if (den == 0) return false;
    u64 t1 = ((u64)(Q2 >> sh) + 1) / den;
    if (t1 >> 24) return false;
    u64 xs = ((u64)x << 16) / (u64)P;                 // x < 2^48, P < 2^56
    if (xs >> 32) return false;
    u64 xp = xs + 1;                                  // x/P < xp / 2^16
    u64 Kup = (((t1 + 1) * xp) >> 16) + 1;            // K < Kup
    if (Kup > g_kmax) return false;
    c.hot++;
    c.quad++;
    const u64 bound = Kup - 1;                        // c^2 * e <= bound
    // divisors e <= bound of Q together with Q/e
    u64 ev[1024];
    T mv[1024];
    int ne = 1;
    ev[0] = 1;
    mv[0] = Q;
    for (int i = 0; i < f.n && f.p[i] <= bound; i++) {
        int cur = ne;
        u64 pw = 1;
        for (int t = 1; t <= f.e[i]; t++) {
            if (pw > bound / f.p[i]) break;
            pw *= f.p[i];
            for (int k = 0; k < cur; k++)
                if (ev[k] <= bound / pw) {
                    ev[ne] = ev[k] * pw;
                    mv[ne] = exact_div(mv[k], pw);
                    ne++;
                }
        }
    }
    u64 cnt = 0;
    for (u64 cc = 1; cc * cc <= bound; cc++) {
        const u64 emax = bound / (cc * cc);
        const u128 s1 = (u128)cc * (u128)P;           // < 2^5 * 2^56
        const u128 s2 = s1 * s1;
        for (int k = 0; k < ne; k++) {
            if (ev[k] > emax) continue;
            u128 m4 = (u128)mv[k] << 2;               // 4*Q/e < 2^127
            if (s2 <= m4) continue;                   // discriminant must be positive (a < b)
            u128 dl = s2 - m4;
            if (!maybe_square(dl)) continue;
            u64 sq = isqrt_u128(dl);
            if ((u128)sq * sq != dl) continue;
            u128 a = (s1 - sq) >> 1, b = (s1 + sq) >> 1;
            if (a + b != s1 || a * b != (u128)mv[k]) die("solve2q: internal error (roots)");
            if (gcdT<u128>(a, b) != 1) continue;
            T y = (T)cc * (Q / (T)b);                 // <= 2Q/P
            if (y <= x) continue;
            cnt++;
            if (c.dump) {
                u128 z;
                if (__builtin_mul_overflow((u128)cc, (u128)(Q / (T)a), &z)) die("--dump: last term overflows 128 bits");
                dump_solution(c, (u128)y, z);
            }
        }
    }
    out = cnt;
    return true;
}

static bool g_old = false;            // --old: use only solve2 (b-loop / d-loop)
static u64 g_small_p = 64;            // numerators below this use solve2 instead of solve2m

#ifdef CHECK
template <class T>
static void check_against_old(Ctx& c, T P, T Q, const Fac& f, T x, u64 r, const char* who) {
    FILE* d = c.dump;
    u64 h = c.hot, fp = c.fastp, gp = c.genp, dt = c.divtests, pr = c.pruned;
    c.dump = nullptr;
    u64 r2 = solve2<T>(c, P, Q, f, x);
    c.dump = d; c.hot = h; c.fastp = fp; c.genp = gp; c.divtests = dt; c.pruned = pr;
    if (r != r2) die("%s and solve2 disagree: P=%s Q=%s x=%s (%" PRIu64 " vs %" PRIu64 ")", who, str128((u128)P).c_str(), str128((u128)Q).c_str(), str128((u128)x).c_str(), r, r2);
}
#endif

// Dispatcher.  With -DCHECK every node solved by solve2q or solve2m is solved again by solve2
// (divisor loops) and the two counts are compared.
template <class T>
static inline u64 solve2x(Ctx& c, T P, T Q, const Fac& f, T x) {
    if (g_old) return solve2<T>(c, P, Q, f, x);
    if (g_kmax && (P >> 56) == 0) {
        T Px;
        if (!__builtin_mul_overflow(P, x, &Px) && Px > Q && Px < 2 * Q) {
            u64 r;
            if (solve2q<T>(c, P, Q, f, x, Px, r)) {
#ifdef CHECK
                check_against_old<T>(c, P, Q, f, x, r, "solve2q");
#endif
                return r;
            }
        }
    }
    if (P < (T)g_small_p || (P >> 62) != 0) return solve2<T>(c, P, Q, f, x);
    u64 r = solve2m<T>(c, P, Q, f, x);
#ifdef CHECK
    check_against_old<T>(c, P, Q, f, x, r, "solve2m");
#endif
    return r;
}

static bool g_sieve_always = false;   // --sieve: use the block sieve for every term (testing)
static bool g_force128 = false;       // --force128: use the 128-bit code path everywhere (testing)
static u64 g_range_lo = 0, g_range_hi = 0;   // --range: restrict the term x_{N-2} (with --prefix)

#ifdef CHECK
static void check_factor(u64 x, const Fac& f) {      // independent of the sieve: trial division
    u64 prod = 1;
    for (int i = 0; i < f.n; i++) {
        u64 p = f.p[i];
        if (i && p <= f.p[i - 1]) die("factor: primes not increasing (x=%" PRIu64 ")", x);
        for (u64 d = 2; d * d <= p && d < 6000000; d++) if (p % d == 0) die("factor: %" PRIu64 " is not prime (x=%" PRIu64 ")", p, x);
        for (int t = 0; t < f.e[i]; t++) prod *= p;
    }
    if (prod != x) die("factor: product mismatch (x=%" PRIu64 ")", x);
}
static void check_advance(u128 p, u128 q, u64 x, u128 P, u128 Q, const Fac& fQ) {
    u128 D = p * x - q, den = q * x, g = gcdT<u128>(D, den);
    if (D / g != P || den / g != Q) die("advance: wrong reduction");
    u128 prod = 1;
    for (int i = 0; i < fQ.n; i++) {
        if (i && fQ.p[i] <= fQ.p[i - 1]) die("advance: primes not increasing");
        for (int t = 0; t < fQ.e[i]; t++) prod *= fQ.p[i];
    }
    if (prod != Q) die("advance: wrong factorisation");
}
#endif

// ------------------------------------------------------------------------------------------
// Three terms left: loop over x and solve the last two in closed form.
// ------------------------------------------------------------------------------------------
template <class T>
static void hot3(Ctx& c, T p, T q, const Fac& fq, u64 lo, u64 hi) {
    Fac fx, fQ;
    T D = p * (T)lo - q;
    int pos = c.n - 3;
    u64 cnt = 0;
    bool sieve = g_sieve_always || hi >= SPF_LIM;
    if (sieve) c.bs.start(lo, hi);
    for (u64 x = lo; x <= hi; x++, D += p) {
        if (sieve) {
            if (x >= c.bs.top) c.bs.next_block();
            c.bs.get(x, fx);
        } else
            factor_term(x, fx);
#ifdef CHECK
        check_factor(x, fx);
#endif
        T P, Q;
        advance<T>(q, fq, fx, D, P, Q, fQ);
#ifdef CHECK
        check_advance((u128)p, (u128)q, x, (u128)P, (u128)Q, fQ);
#endif
        c.pre[pos] = x;
        cnt += solve2x<T>(c, P, Q, fQ, (T)x);
    }
    c.level[pos + 1] += hi - lo + 1;
    c.count += cnt;
}

// Range of the next term: k terms left (k >= 2), remainder p/q, previous term m.
//   x > m,  x > q/p  (1/x < p/q because more terms follow),  x < k*q/p  (the k remaining terms
//   are distinct and >= x, so p/q < k/x).
static inline bool term_range(int k, u128 p, u128 q, u64 m, u64& lo, u64& hi) {
    u128 l = q / p + 1;
    if (l <= m) l = (u128)m + 1;
    u128 kq;
    if (__builtin_mul_overflow((u128)k, q, &kq)) die("k*q overflows 128 bits");
    u128 h = (kq - 1) / p;
    if (h < l) return false;
    if (h >> 63) die("term range exceeds 63 bits");
    lo = (u64)l;
    hi = (u64)h;
    return true;
}

static void dfs(Ctx& c, int k, u128 p, u128 q, const Fac& fq, u64 m) {
    if (k == 1) {
        if (p == 1 && q > m) {
            c.count++;
            if (c.dump) {
                for (int i = 0; i < c.n - 1; i++) fprintf(c.dump, "%" PRIu64 " ", c.pre[i]);
                fprintf(c.dump, "%s\n", str128(q).c_str());
            }
        }
        return;
    }
    if (k == 2) {
        c.count += solve2x<u128>(c, p, q, fq, (u128)m);
        return;
    }
    u64 lo, hi;
    if (!term_range(k, p, q, m, lo, hi)) return;
    // all intermediate values are bounded by q*hi*2 and p*hi
    u128 qh, ph;
    if (__builtin_mul_overflow(q, (u128)hi, &qh) || (qh >> 125) || __builtin_mul_overflow(p, (u128)hi, &ph) || (ph >> 125))
        die("remainder denominator exceeds 125 bits (prefix starts %" PRIu64 ")", c.pre[0]);
    if (c.rk == k) {                                  // restriction of the job (top level only)
        lo = std::max(lo, c.range_lo);
        hi = std::min(hi, c.range_hi);
        if (lo > hi) return;
    }
    if (k == 3) {
        if (!g_force128 && (qh >> 61) == 0 && (ph >> 61) == 0)
            hot3<u64>(c, (u64)p, (u64)q, fq, lo, hi);
        else
            hot3<u128>(c, p, q, fq, lo, hi);
        return;
    }
    Fac fx, fQ;
    int pos = c.n - k;
    for (u64 x = lo; x <= hi; x++) {
        factor_term(x, fx);
        u128 D = p * x - q, P, Q;
        advance<u128>(q, fq, fx, D, P, Q, fQ);
#ifdef CHECK
        check_advance(p, q, x, P, Q, fQ);
#endif
        c.pre[pos] = x;
        c.level[pos + 1]++;
        dfs(c, k - 1, P, Q, fQ, x);
    }
}

// ------------------------------------------------------------------------------------------
// Jobs.  The tree is cut at prefix length --split (default N-4, i.e. four terms left):
//   * four terms left: the values of the next term are grouped into intervals whose exact number
//     of two-terms-left nodes is about --chunk             (job key  "x1,..,xd:a-b");
//   * a single prefix with three terms left and more than --chunk values of the next term is cut
//     into ranges of that term                             (job key  "x1,..,xd/a-b");
//   * with --split < N-4 a job is a whole prefix           (job key  "x1,..,xd").
// Every job is independent; the count is the sum over all jobs.
// ------------------------------------------------------------------------------------------
struct Job {
    int d = 0;
    u64 pre[20];
    u128 p = 1, q = 1;
    Fac fq;
    u64 lo = 0, hi = 0;      // restriction of the next term (hi == 0: none)
    u64 weight = 0;
    bool exact = false;      // weight is exactly the number of two-terms-left nodes of the job
    int tag = 0;             // --samples: bucket label
    std::string key;
};

static int g_n, g_split = -1;
static u64 g_chunk = (u64)1 << 24;
static std::vector<Job> jobs;

static std::string prefix_key(const u64* pre, int d) {
    std::string s;
    for (int i = 0; i < d; i++) {
        if (i) s += ",";
        s += std::to_string(pre[i]);
    }
    return s.empty() ? "-" : s;
}

static void add_job(const u64* pre, int d, u128 p, u128 q, const Fac& fq, u64 lo, u64 hi, u64 weight, bool exact, char sep) {
    Job j;
    j.d = d;
    memcpy(j.pre, pre, sizeof(u64) * d);
    j.p = p; j.q = q; j.fq = fq;
    j.lo = lo; j.hi = hi;
    j.weight = weight; j.exact = exact;
    j.key = prefix_key(pre, d);
    if (hi) j.key += sep + std::to_string(lo) + "-" + std::to_string(hi);
    jobs.push_back(std::move(j));
}

static void gen_jobs(u64* pre, int d, u128 p, u128 q, const Fac& fq) {
    int k = g_n - d;
    u64 m = d ? pre[d - 1] : 0;
    if (k <= 2) { add_job(pre, d, p, q, fq, 0, 0, 1, false, 0); return; }
    u64 lo, hi;
    if (!term_range(k, p, q, m, lo, hi)) return;
    if (k == 3) {
        if (g_range_hi) {                            // --range (only with --prefix of length N-3)
            lo = std::max(lo, g_range_lo);
            hi = std::min(hi, g_range_hi);
            if (lo > hi) return;
        }
        for (u64 a = lo;;) {
            u64 b = (hi - a >= g_chunk) ? a + g_chunk - 1 : hi;
            add_job(pre, d, p, q, fq, a, b, b - a + 1, true, '/');
            if (b == hi) break;
            a = b + 1;
        }
        return;
    }
    if (d >= g_split && k >= 5) {
        add_job(pre, d, p, q, fq, 0, 0, (u64)std::min<u128>(q / p, (u128)1 << 62), false, 0);
        return;
    }
    u128 qh, ph;
    if (__builtin_mul_overflow(q, (u128)hi, &qh) || (qh >> 125) || __builtin_mul_overflow(p, (u128)hi, &ph) || (ph >> 125))
        die("remainder denominator exceeds 125 bits");
    if (d >= g_split) {
        // four terms left: group the values of the next term by their exact number of nodes
        u64 a = lo, w = 0;
        for (u64 x = lo; x <= hi; x++) {
            u128 D = p * x - q, den = q * x, g = gcdT<u128>(D, den);
            u64 l3, h3, R = 0;
            if (term_range(3, D / g, den / g, x, l3, h3)) R = h3 - l3 + 1;
            if (R > g_chunk) {
                if (x > a) add_job(pre, d, p, q, fq, a, x - 1, w, true, ':');
                Fac fx, fQ;
                factor_term(x, fx);
                u128 P, Q;
                advance<u128>(q, fq, fx, D, P, Q, fQ);
                pre[d] = x;
                gen_jobs(pre, d + 1, P, Q, fQ);      // three terms left: ranges of the next term
                a = x + 1;
                w = 0;
            } else {
                w += R;
                if (w >= g_chunk) { add_job(pre, d, p, q, fq, a, x, w, true, ':'); a = x + 1; w = 0; }
            }
        }
        if (a <= hi) add_job(pre, d, p, q, fq, a, hi, w, true, ':');
        return;
    }
    Fac fx, fQ;
    for (u64 x = lo; x <= hi; x++) {
        factor_term(x, fx);
        u128 D = p * x - q, P, Q;
        advance<u128>(q, fq, fx, D, P, Q, fQ);
        pre[d] = x;
        gen_jobs(pre, d + 1, P, Q, fQ);
    }
}

struct Result { u64 count, hot, fastp, genp, divtests, pruned, mitm, matches, quad; double cpu; u64 level[20]; };

static Result run_job(const Job& j, Ctx& c) {
    Result r;
    u64 c0 = c.count, h0 = c.hot, f0 = c.fastp, g0 = c.genp, d0 = c.divtests, p0 = c.pruned, m0 = c.mitm, x0 = c.matches, q0 = c.quad;
    u64 lv[20];
    memcpy(lv, c.level, sizeof lv);
    double t0 = thread_cpu_now();
    memcpy(c.pre, j.pre, sizeof(u64) * j.d);
    c.rk = j.hi ? g_n - j.d : 0;
    c.range_lo = j.lo;
    c.range_hi = j.hi;
    dfs(c, g_n - j.d, j.p, j.q, j.fq, j.d ? j.pre[j.d - 1] : 0);
    c.rk = 0;
    r.cpu = thread_cpu_now() - t0;
    r.count = c.count - c0; r.hot = c.hot - h0; r.fastp = c.fastp - f0; r.genp = c.genp - g0;
    r.divtests = c.divtests - d0; r.pruned = c.pruned - p0; r.mitm = c.mitm - m0; r.matches = c.matches - x0; r.quad = c.quad - q0;
    for (int i = 0; i < 20; i++) r.level[i] = c.level[i] - lv[i];
    if (j.exact && r.hot != j.weight)
        die("internal error: job %s visited %" PRIu64 " two-term nodes, %" PRIu64 " expected", j.key.c_str(), r.hot, j.weight);
    return r;
}

// Follow a prefix "a,b,c" from the remainder 1/1.  Returns false if the prefix is complete
// (length N); *solution then tells whether it is a solution.
static int walk_prefix(const char* s, u64* pre, u128& p, u128& q, Fac& fq, bool* complete, bool* solution) {
    int d0 = 0;
    p = 1; q = 1; fq.n = 0;
    *complete = false;
    while (*s) {
        char* e;
        u64 x = strtoull(s, &e, 10);
        if (e == s) die("bad prefix");
        s = (*e == ',') ? e + 1 : e;
        if (d0 >= g_n) die("prefix longer than N");
        if (x <= (d0 ? pre[d0 - 1] : 0)) die("prefix must be increasing");
        if ((u128)x * p <= q && !(d0 == g_n - 1 && (u128)x * p == q)) die("prefix: 1/%" PRIu64 " exceeds the remainder", x);
        if (d0 == g_n - 1) { *complete = true; *solution = ((u128)x * p == q); return d0; }
        Fac fx, fQ;
        factor_term(x, fx);
        u128 D = p * x - q, P, Q;
        advance<u128>(q, fq, fx, D, P, Q, fQ);
        p = P; q = Q; fq = fQ;
        pre[d0++] = x;
    }
    return d0;
}

static void usage() {
    fprintf(stderr,
        "usage: a006585 N [options]\n"
        "  -t T            worker threads (default: hardware concurrency)\n"
        "  --split D       prefix length at which the tree is cut into jobs (default N-4)\n"
        "  --chunk C       target number of two-terms-left nodes per job (default 2^24)\n"
        "  --ckpt FILE     checkpoint file: finished jobs are appended, and skipped on restart\n"
        "  --merge FILE    also skip the jobs recorded in FILE (read only; may be repeated)\n"
        "  --shard I/M     run only the jobs number I, I+M, I+2M, .. of the sorted job list\n"
        "  --jobs          list the jobs and exit\n"
        "  --dump FILE     write every solution to FILE (single thread; small N only)\n"
        "  --prefix a,b,.. count only the solutions that start with this prefix\n"
        "  --range LO,HI   with --prefix of length N-3: only LO <= x_{N-2} <= HI\n"
        "  --samples FILE  time the sub-ranges listed by 'levels N --sample ..' (feasibility estimate)\n"
        "  --spf L         size of the smallest-prime-factor table (default 2^24)\n"
        "  --sieve         factor every term with the block sieve (test of the large-term path)\n"
        "  --force128      use 128-bit arithmetic everywhere (test of the large-denominator path)\n"
        "  --old           two-term nodes: divisor loops only, no meet in the middle (cross-check)\n"
        "  --smallp B      two-term nodes with numerator < B use the divisor loops (default 64, minimum 2)\n"
        "  --kmax K        upper-half nodes: quadratic method when the bound K is <= K (default 64, 0 = off)\n");
    exit(1);
}

int main(int argc, char** argv) {
    if (argc < 2) usage();
    g_n = atoi(argv[1]);
    if (g_n < 1 || g_n > 12) die("N out of range");
    int nthreads = (int)std::thread::hardware_concurrency();
    const char* ckpt = nullptr;
    const char* dumpf = nullptr;
    const char* prefix = nullptr;
    const char* samples = nullptr;
    std::vector<const char*> merges;
    bool listjobs = false;
    u64 shard_i = 0, shard_m = 1;
    for (int i = 2; i < argc; i++) {
        std::string a = argv[i];
        auto next = [&]() -> const char* { if (i + 1 >= argc) usage(); return argv[++i]; };
        if (a == "-t") nthreads = atoi(next());
        else if (a == "--split") g_split = atoi(next());
        else if (a == "--chunk") g_chunk = strtoull(next(), 0, 10);
        else if (a == "--ckpt") ckpt = next();
        else if (a == "--merge") merges.push_back(next());
        else if (a == "--dump") dumpf = next();
        else if (a == "--prefix") prefix = next();
        else if (a == "--samples") samples = next();
        else if (a == "--jobs") listjobs = true;
        else if (a == "--spf") SPF_LIM = (u32)strtoull(next(), 0, 10);
        else if (a == "--sieve") g_sieve_always = true;
        else if (a == "--force128") g_force128 = true;
        else if (a == "--old") g_old = true;
        else if (a == "--kmax") { g_kmax = strtoull(next(), 0, 10); if (g_kmax > 1023) g_kmax = 1023; }
        else if (a == "--smallp") { g_small_p = strtoull(next(), 0, 10); if (g_small_p < 2) g_small_p = 2; }
        else if (a == "--shard") {
            const char* r = next();
            char* e;
            shard_i = strtoull(r, &e, 10);
            if (*e != '/') usage();
            shard_m = strtoull(e + 1, 0, 10);
            if (shard_m < 1 || shard_i >= shard_m) usage();
        }
        else if (a == "--range") {
            const char* r = next();
            char* e;
            g_range_lo = strtoull(r, &e, 10);
            if (*e != ',') usage();
            g_range_hi = strtoull(e + 1, 0, 10);
            if (g_range_lo < 1 || g_range_hi < g_range_lo) usage();
        }
        else usage();
    }
    if (nthreads < 1) nthreads = 1;
    if (g_chunk < 1) g_chunk = 1;
    if (g_split < 0) g_split = std::max(0, g_n - 4);
    if (dumpf) nthreads = 1;
    double t_start = wall_now();
    init_spf();
    init_prime_inv();
    init_squares();

    u64 pre[20];
    u128 p = 1, q = 1;
    Fac fq;
    fq.n = 0;
    if (samples) {
        // one job per line  "S <bucket> <prefix> <lo> <hi> ..."  (prefix of length N-3)
        FILE* f = fopen(samples, "r");
        if (!f) die("cannot open %s", samples);
        char line[1024], pfx[512];
        int b;
        u64 lo, hi;
        while (fgets(line, sizeof line, f)) {
            if (sscanf(line, "S %d %511s %" SCNu64 " %" SCNu64, &b, pfx, &lo, &hi) != 4) continue;
            bool complete, sol;
            int d0 = walk_prefix(pfx, pre, p, q, fq, &complete, &sol);
            if (complete || d0 != g_n - 3) die("--samples: prefix %s does not have length N-3", pfx);
            add_job(pre, d0, p, q, fq, lo, hi, hi - lo + 1, false, '/');
            jobs.back().tag = b;
        }
        fclose(f);
    } else {
        int d0 = 0;
        if (prefix) {
            bool complete, sol;
            d0 = walk_prefix(prefix, pre, p, q, fq, &complete, &sol);
            if (complete) {                               // complete prefix: either a solution or not
                printf("n=%d prefix=%s count=%d\n", g_n, prefix, sol ? 1 : 0);
                return 0;
            }
        }
        if (g_range_hi && d0 != g_n - 3) die("--range needs --prefix of length N-3");
        int save = g_split;
        g_split = std::max(g_split, d0);                  // split relative to the given prefix
        gen_jobs(pre, d0, p, q, fq);
        g_split = save;
        std::stable_sort(jobs.begin(), jobs.end(), [](const Job& a, const Job& b) { return a.weight > b.weight; });
    }
    if (listjobs) {
        for (auto& j : jobs) printf("%s  weight=%" PRIu64 "%s\n", j.key.c_str(), j.weight, j.exact ? "" : " (estimate)");
        u64 w = 0;
        bool ex = true;
        for (auto& j : jobs) { w += j.weight; ex = ex && j.exact; }
        printf("%zu jobs", jobs.size());
        if (ex) printf(", %" PRIu64 " two-term nodes in total, largest job %" PRIu64, w, jobs.empty() ? 0 : jobs[0].weight);
        printf("\n");
        return 0;
    }

    // checkpoints
    std::map<std::string, u64> done;
    Result tot;
    memset(&tot, 0, sizeof tot);
    double cpu_prev = 0;
    FILE* ck = nullptr;
    char header[512], rng[64] = "-";
    if (g_range_hi) snprintf(rng, sizeof rng, "%" PRIu64 ",%" PRIu64, g_range_lo, g_range_hi);
    snprintf(header, sizeof header, "# a006585 n=%d prefix=%s range=%s split=%d chunk=%" PRIu64, g_n, prefix ? prefix : "-", rng, g_split, g_chunk);
    bool torn = false;
    auto load = [&](const char* name, bool must_exist) -> bool {
        torn = false;
        FILE* f = fopen(name, "r");
        if (!f) {
            if (must_exist) die("cannot open %s", name);
            return false;
        }
        char line[1024];
        bool first = true, any = false;
        while (fgets(line, sizeof line, f)) {
            size_t L = strlen(line);
            if (L == 0 || line[L - 1] != '\n') { torn = true; break; }   // torn last line: ignore
            line[L - 1] = 0;
            if (first) {
                if (strcmp(line, header) != 0) die("checkpoint %s belongs to a different run:\n  %s\n  %s", name, line, header);
                first = false;
                any = true;
                continue;
            }
            char key[512];
            u64 cnt, hot;
            double cpu;
            if (sscanf(line, "J %511s %" SCNu64 " %" SCNu64 " %lf", key, &cnt, &hot, &cpu) == 4) {
                auto it = done.find(key);
                if (it == done.end()) { done[key] = cnt; tot.count += cnt; tot.hot += hot; cpu_prev += cpu; }
                else if (it->second != cnt) die("job %s has two different counts in the checkpoints", key);
            }
        }
        fclose(f);
        return any;
    };
    if (samples && (ckpt || !merges.empty())) die("--samples cannot be combined with checkpoints");
    for (const char* mfile : merges) load(mfile, true);
    if (ckpt) {
        bool had = load(ckpt, false);
        ck = fopen(ckpt, had ? "a" : "w");
        if (!ck) die("cannot open checkpoint %s", ckpt);
        if (!had) { fprintf(ck, "%s\n", header); fflush(ck); }
        else if (torn) { fprintf(ck, "\n"); fflush(ck); }       // finish a torn last line
    }
    size_t skipped = 0, other_shards = 0;
    std::vector<size_t> todo;
    for (size_t i = 0; i < jobs.size(); i++) {
        if (done.count(jobs[i].key)) { skipped++; continue; }
        if (i % shard_m != shard_i) { other_shards++; continue; }
        todo.push_back(i);
    }
    if (skipped != done.size()) die("the checkpoints contain jobs that are not part of this run");
    u64 wsum = 0;
    bool wexact = true;
    for (auto& j : jobs) { wsum += j.weight; wexact = wexact && j.exact; }
    fprintf(stderr, "n=%d: %zu jobs (%zu already in checkpoints, %zu left to other shards), %d threads", g_n, jobs.size(), skipped, other_shards, nthreads);
    if (wexact && !samples) fprintf(stderr, ", %" PRIu64 " two-term nodes in total", wsum);
    fprintf(stderr, "\n");

    std::atomic<size_t> next(0);
    std::mutex mu;
    double cpu_new = 0;
    FILE* dump = nullptr;
    if (dumpf) { dump = fopen(dumpf, "w"); if (!dump) die("cannot open %s", dumpf); }
    std::vector<Result> sres(samples ? jobs.size() : 0);
    auto worker = [&]() {
        Ctx c;
        c.n = g_n;
        c.dump = dump;
        for (;;) {
            size_t i = next.fetch_add(1);
            if (i >= todo.size()) break;
            const Job& j = jobs[todo[i]];
            Result r = run_job(j, c);
            std::lock_guard<std::mutex> lk(mu);
            tot.count += r.count; tot.hot += r.hot; tot.fastp += r.fastp; tot.genp += r.genp; tot.divtests += r.divtests; tot.pruned += r.pruned; tot.mitm += r.mitm; tot.matches += r.matches; tot.quad += r.quad;
            for (int t = 0; t < 20; t++) tot.level[t] += r.level[t];
            cpu_new += r.cpu;
            if (samples) sres[todo[i]] = r;
            if (ck) {
                fprintf(ck, "J %s %" PRIu64 " %" PRIu64 " %.3f\n", j.key.c_str(), r.count, r.hot, r.cpu);
                fflush(ck);
            }
        }
    };
    std::vector<std::thread> th;
    for (int t = 0; t < nthreads; t++) th.emplace_back(worker);
    for (auto& t : th) t.join();
    if (ck) fclose(ck);
    if (dump) fclose(dump);
    double wall = wall_now() - t_start;
    if (samples) {
        // R <bucket> <nodes> <solutions> <cpu seconds> <size-pruned nodes> <key>
        for (size_t i = 0; i < jobs.size(); i++)
            printf("R %d %" PRIu64 " %" PRIu64 " %.6f %" PRIu64 " %s\n", jobs[i].tag, sres[i].hot, sres[i].count, sres[i].cpu, sres[i].pruned, jobs[i].key.c_str());
        fprintf(stderr, "samples: %zu ranges, %" PRIu64 " two-term nodes (quadratic %" PRIu64 ", size-pruned %" PRIu64 ", meet-in-the-middle %" PRIu64 ", divisor loops %" PRIu64 "), cpu=%.2fs wall=%.2fs threads=%d\n",
                jobs.size(), tot.hot, tot.quad, tot.pruned, tot.mitm, tot.fastp + tot.genp, cpu_new, wall, nthreads);
        return 0;
    }
    bool partial = other_shards > 0;
    printf("n=%d", g_n);
    if (prefix) printf(" prefix=%s", prefix);
    printf(" %s=%" PRIu64 " wall=%.2fs cpu=%.2fs threads=%d jobs=%zu", partial ? "partial_count" : "count", tot.count, wall, cpu_new + cpu_prev, nthreads, jobs.size());
    if (skipped) printf(" (resumed: %zu jobs, %.2fs cpu from checkpoints)", skipped, cpu_prev);
    if (partial) printf(" (INCOMPLETE: %zu jobs belong to other shards)", other_shards);
    printf("\n");
    if (!partial && wexact && tot.hot != wsum) die("internal error: %" PRIu64 " two-term nodes visited, %" PRIu64 " expected", tot.hot, wsum);
    fprintf(stderr, "  two-term nodes=%" PRIu64 " (quadratic %" PRIu64 ", size-pruned %" PRIu64 ", meet-in-the-middle %" PRIu64 ", b-loop %" PRIu64 ", d-loop %" PRIu64 "), residue matches=%" PRIu64 ", divisor candidates=%" PRIu64 "\n",
            tot.hot, tot.quad, tot.pruned, tot.mitm, tot.fastp, tot.genp, tot.matches, tot.divtests);
    fprintf(stderr, "  (per-method statistics cover only the jobs run now, not those taken from checkpoints)\n");
    return 0;
}
