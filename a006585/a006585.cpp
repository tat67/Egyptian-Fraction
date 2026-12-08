// a006585.cpp -- exact count of the solutions of
//
//        1 = 1/x_1 + 1/x_2 + ... + 1/x_n ,      0 < x_1 < x_2 < ... < x_n          (OEIS A006585)
//
// Exhaustive depth-first search on exact rationals.  There is no floating point in any
// decision or count (doubles are used only to order jobs and to print timings).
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

// b mod P.  For 128-bit operands the quotient is first estimated in floating point and the
// remainder then fixed exactly, which is much faster than the generic 128/128 division; the
// result is exact in every case (the estimate is only a starting point).
template <class T> static inline T modT(T b, T P);
template <> inline u64 modT<u64>(u64 b, u64 P) { return b % P; }
template <> inline u128 modT<u128>(u128 b, u128 P) {
    if ((b >> 64) == 0 && (P >> 64) == 0) return (u64)b % (u64)P;
    if (b < P) return b;
    double qd = (double)b / (double)P;
    if (qd < 9e15) {
        u64 qh = (u64)qd;
        u128 r = b - (u128)qh * P;                    // exact modulo 2^128
        for (int k = 0; k < 4; k++) {
            if (r < P) return r;
            if ((__int128)r < 0) r += P; else r -= P;
        }
    }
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

static bool g_sieve_always = false;   // --sieve: use the block sieve for every term (testing)
static bool g_force128 = false;       // --force128: use the 128-bit code path everywhere (testing)
static u64 g_range_lo = 0, g_range_hi = 0;   // --range: restrict the term x_{N-2} (with --prefix)

#ifdef CHECK
static void check_factor(u64 x, const Fac& f) {      // independent of the sieve: trial division
    u64 prod = 1;
    for (int i = 0; i < f.n; i++) {
        u64 p = f.p[i];
        if (i && p <= f.p[i - 1]) die("factor: primes not increasing (x=%" PRIu64 ")", x);
        for (u64 d = 2; d * d <= p && d < 4000000; d++) if (p % d == 0) die("factor: %" PRIu64 " is not prime (x=%" PRIu64 ")", p, x);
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
        cnt += solve2<T>(c, P, Q, fQ, (T)x);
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
        c.count += solve2<u128>(c, p, q, fq, (u128)m);
        return;
    }
    u64 lo, hi;
    if (!term_range(k, p, q, m, lo, hi)) return;
    // all intermediate values are bounded by q*hi*2 and p*hi
    u128 qh, ph;
    if (__builtin_mul_overflow(q, (u128)hi, &qh) || (qh >> 125) || __builtin_mul_overflow(p, (u128)hi, &ph) || (ph >> 125))
        die("remainder denominator exceeds 125 bits (prefix starts %" PRIu64 ")", c.pre[0]);
    if (k == 3) {
        if (g_range_hi) {
            lo = std::max(lo, g_range_lo);
            hi = std::min(hi, g_range_hi);
            if (lo > hi) return;
        }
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
// Jobs: independent prefixes (x_1..x_d).  A prefix is split further while it is shorter than
// --split, or while its remainder is smaller than 1/--heavy (those subtrees are the large
// ones), but never below three remaining terms.
// ------------------------------------------------------------------------------------------
struct Job {
    int d;
    u64 pre[20];
    u128 p, q;
    Fac fq;
    double weight;
    std::string key;
};

static int g_n, g_split = -1;
static u64 g_heavy = 200;
static std::vector<Job> jobs;

static std::string prefix_key(const u64* pre, int d) {
    std::string s;
    for (int i = 0; i < d; i++) {
        if (i) s += ",";
        s += std::to_string(pre[i]);
    }
    return s.empty() ? "-" : s;
}

static void gen_jobs(u64* pre, int d, u128 p, u128 q, const Fac& fq) {
    int k = g_n - d;
    u64 m = d ? pre[d - 1] : 0;
    bool leaf = (k <= 3) || (d >= g_split && q / p < g_heavy);
    if (leaf) {
        Job j;
        j.d = d;
        memcpy(j.pre, pre, sizeof(u64) * d);
        j.p = p; j.q = q; j.fq = fq;
        j.weight = (double)(u64)std::min<u128>(q / p, (u128)1 << 62) * (k >= 3 ? 1.0 + k : 1.0);
        j.key = prefix_key(pre, d);
        jobs.push_back(j);
        return;
    }
    u64 lo, hi;
    if (!term_range(k, p, q, m, lo, hi)) return;
    Fac fx, fQ;
    for (u64 x = lo; x <= hi; x++) {
        factor_term(x, fx);
        u128 D = p * x - q, P, Q;
        advance<u128>(q, fq, fx, D, P, Q, fQ);
        pre[d] = x;
        gen_jobs(pre, d + 1, P, Q, fQ);
    }
}

struct Result { u64 count, hot, fastp, genp, divtests, pruned; double cpu; u64 level[20]; };

static Result run_job(const Job& j, Ctx& c) {
    Result r;
    u64 c0 = c.count, h0 = c.hot, f0 = c.fastp, g0 = c.genp, d0 = c.divtests, p0 = c.pruned;
    u64 lv[20];
    memcpy(lv, c.level, sizeof lv);
    double t0 = thread_cpu_now();
    memcpy(c.pre, j.pre, sizeof(u64) * j.d);
    dfs(c, g_n - j.d, j.p, j.q, j.fq, j.d ? j.pre[j.d - 1] : 0);
    r.cpu = thread_cpu_now() - t0;
    r.count = c.count - c0; r.hot = c.hot - h0; r.fastp = c.fastp - f0; r.genp = c.genp - g0;
    r.divtests = c.divtests - d0; r.pruned = c.pruned - p0;
    for (int i = 0; i < 20; i++) r.level[i] = c.level[i] - lv[i];
    return r;
}

static void usage() {
    fprintf(stderr,
        "usage: a006585 N [options]\n"
        "  -t T            worker threads (default: hardware concurrency)\n"
        "  --split D       minimum prefix length of a job (default N-4)\n"
        "  --heavy H       keep splitting while remainder < 1/H (default 200)\n"
        "  --ckpt FILE     checkpoint file: finished jobs are appended, and skipped on restart\n"
        "  --dump FILE     write every solution to FILE (single thread; small N only)\n"
        "  --prefix a,b,.. count only the solutions that start with this prefix\n"
        "  --jobs          list the jobs and exit\n"
        "  --spf L         size of the smallest-prime-factor table (default 2^24)\n"
        "  --range LO,HI   with --prefix of length N-3: only LO <= x_{N-2} <= HI\n"
        "  --sieve         factor every term with the block sieve (test of the large-term path)\n"
        "  --force128      use 128-bit arithmetic everywhere (test of the large-denominator path)\n");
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
    bool listjobs = false;
    for (int i = 2; i < argc; i++) {
        std::string a = argv[i];
        auto next = [&]() -> const char* { if (i + 1 >= argc) usage(); return argv[++i]; };
        if (a == "-t") nthreads = atoi(next());
        else if (a == "--split") g_split = atoi(next());
        else if (a == "--heavy") g_heavy = strtoull(next(), 0, 10);
        else if (a == "--ckpt") ckpt = next();
        else if (a == "--dump") dumpf = next();
        else if (a == "--prefix") prefix = next();
        else if (a == "--jobs") listjobs = true;
        else if (a == "--spf") SPF_LIM = (u32)strtoull(next(), 0, 10);
        else if (a == "--sieve") g_sieve_always = true;
        else if (a == "--force128") g_force128 = true;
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
    if (g_split < 0) g_split = std::max(0, g_n - 4);
    if (dumpf) nthreads = 1;
    double t_start = wall_now();
    init_spf();
    init_prime_inv();

    // root (or --prefix) state
    u64 pre[20];
    int d0 = 0;
    u128 p = 1, q = 1;
    Fac fq;
    fq.n = 0;
    if (prefix) {
        const char* s = prefix;
        while (*s) {
            char* e;
            u64 x = strtoull(s, &e, 10);
            if (e == s) die("bad --prefix");
            s = (*e == ',') ? e + 1 : e;
            if (d0 >= g_n) die("--prefix longer than N");
            if (x <= (d0 ? pre[d0 - 1] : 0)) die("--prefix must be increasing");
            if ((u128)x * p <= q && !(d0 == g_n - 1 && (u128)x * p == q)) die("--prefix: 1/%" PRIu64 " exceeds the remainder", x);
            if (d0 == g_n - 1) {                       // complete prefix: either a solution or not
                printf("n=%d prefix=%s count=%d\n", g_n, prefix, (u128)x * p == q ? 1 : 0);
                return 0;
            }
            Fac fx, fQ;
            factor_term(x, fx);
            u128 D = p * x - q, P, Q;
            advance<u128>(q, fq, fx, D, P, Q, fQ);
            p = P; q = Q; fq = fQ;
            pre[d0++] = x;
        }
    }
    {
        // split relative to the given prefix
        int save = g_split;
        g_split = std::max(g_split, d0);
        gen_jobs(pre, d0, p, q, fq);
        g_split = save;
    }
    std::stable_sort(jobs.begin(), jobs.end(), [](const Job& a, const Job& b) { return a.weight > b.weight; });
    if (listjobs) {
        for (auto& j : jobs) printf("%s  rem=%s/%s\n", j.key.c_str(), str128(j.p).c_str(), str128(j.q).c_str());
        printf("%zu jobs\n", jobs.size());
        return 0;
    }

    // checkpoint
    std::map<std::string, u64> done;
    Result tot;
    memset(&tot, 0, sizeof tot);
    double cpu_prev = 0;
    FILE* ck = nullptr;
    char header[256];
    snprintf(header, sizeof header, "# a006585 n=%d prefix=%s split=%d heavy=%" PRIu64, g_n, prefix ? prefix : "-", g_split, g_heavy);
    if (ckpt) {
        FILE* f = fopen(ckpt, "r");
        if (f) {
            char line[1024];
            bool first = true;
            while (fgets(line, sizeof line, f)) {
                size_t L = strlen(line);
                if (L == 0 || line[L - 1] != '\n') break;        // torn last line: ignore
                line[L - 1] = 0;
                if (first) {
                    if (strcmp(line, header) != 0) die("checkpoint %s belongs to a different run:\n  %s\n  %s", ckpt, line, header);
                    first = false;
                    continue;
                }
                char key[512];
                u64 cnt, hot;
                double cpu;
                if (sscanf(line, "J %511s %" SCNu64 " %" SCNu64 " %lf", key, &cnt, &hot, &cpu) == 4) {
                    if (!done.count(key)) { done[key] = cnt; tot.count += cnt; tot.hot += hot; cpu_prev += cpu; }
                }
            }
            fclose(f);
            // rewrite without a torn tail
        }
        ck = fopen(ckpt, done.empty() ? "w" : "a");
        if (!ck) die("cannot open checkpoint %s", ckpt);
        if (done.empty()) { fprintf(ck, "%s\n", header); fflush(ck); }
    }
    size_t skipped = done.size();
    std::vector<const Job*> todo;
    for (auto& j : jobs) if (!done.count(j.key)) todo.push_back(&j);
    fprintf(stderr, "n=%d: %zu jobs (%zu already in checkpoint), %d threads\n", g_n, jobs.size(), jobs.size() - todo.size(), nthreads);
    if (skipped > jobs.size() - todo.size()) die("checkpoint contains jobs that are not part of this run");

    std::atomic<size_t> next(0);
    std::mutex mu;
    double cpu_new = 0;
    FILE* dump = nullptr;
    if (dumpf) { dump = fopen(dumpf, "w"); if (!dump) die("cannot open %s", dumpf); }
    auto worker = [&]() {
        Ctx c;
        c.n = g_n;
        c.dump = dump;
        for (;;) {
            size_t i = next.fetch_add(1);
            if (i >= todo.size()) break;
            const Job& j = *todo[i];
            Result r = run_job(j, c);
            std::lock_guard<std::mutex> lk(mu);
            tot.count += r.count; tot.hot += r.hot; tot.fastp += r.fastp; tot.genp += r.genp; tot.divtests += r.divtests; tot.pruned += r.pruned;
            for (int t = 0; t < 20; t++) tot.level[t] += r.level[t];
            cpu_new += r.cpu;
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
    printf("n=%d", g_n);
    if (prefix) printf(" prefix=%s", prefix);
    printf(" count=%" PRIu64 " wall=%.2fs cpu=%.2fs threads=%d jobs=%zu", tot.count, wall, cpu_new + cpu_prev, nthreads, jobs.size());
    if (skipped) printf(" (resumed: %zu jobs, %.2fs cpu from checkpoint)", skipped, cpu_prev);
    printf("\n");
    fprintf(stderr, "  two-term nodes=%" PRIu64 " (size-pruned %" PRIu64 ", b-loop %" PRIu64 ", d-loop %" PRIu64 "), candidates examined=%" PRIu64 "\n",
            tot.hot, tot.pruned, tot.fastp, tot.genp, tot.divtests);
    fprintf(stderr, "  prefixes visited by length:");
    for (int t = 1; t < g_n; t++) fprintf(stderr, " %d:%" PRIu64, t, tot.level[t]);
    fprintf(stderr, "\n");
    return 0;
}
