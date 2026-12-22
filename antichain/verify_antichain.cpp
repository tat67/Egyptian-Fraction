// verify_antichain.cpp -- exact verification (integer arithmetic only, no floating point), elements of any size.
// Each non-empty input line is a set T of positive integers.  For every line the program checks:
//   (0) |T| = SIZE, if SIZE is given;   (1) the elements are distinct and >= 2;   (2) no element divides another;
//   (3) sum_{n in T} 1/n == 1 exactly, over the common denominator L = lcm(T):  sum L/n == L.
// It also counts repeated sets (a set listed twice is an error).
//   g++ -O2 -o verify_antichain verify_antichain.cpp && ./verify_antichain solutions_min.txt 43 [-q]
//   -q : print only the lines that fail and the summary.   Exit code 0 iff ALL OK.
//
// History: until 2026-12 this program used unsigned __int128.  It reported "lcm does not fit" for large sets and, worse, its
// parser wrapped silently modulo 2^128, so that an element >= 2^128 could make it reject a valid set or accept an invalid one.
// Numbers are now arbitrary-size (class Big below: base 2^32, schoolbook), so there is no size limit and nothing can wrap.
// The controls are in tests/verifier_gate.py.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <fstream>
#include <sstream>
#include <algorithm>
#include <set>
typedef uint32_t u32; typedef uint64_t u64;
struct Big {                                   // non-negative integer, little-endian base 2^32, no leading zero limbs; 0 = {}
    std::vector<u32> a;
    Big(u32 x = 0) { if (x) a.push_back(x); }
    void trim() { while (!a.empty() && a.back() == 0) a.pop_back(); }
    bool zero() const { return a.empty(); }
    void muladd(u32 m, u32 c) { u64 k = c; for (u32& x : a) { k += (u64)x * m; x = (u32)k; k >>= 32; } if (k) a.push_back((u32)k); trim(); }
};
static int cmp(const Big& x, const Big& y) {
    if (x.a.size() != y.a.size()) return x.a.size() < y.a.size() ? -1 : 1;
    for (size_t i = x.a.size(); i-- > 0;) if (x.a[i] != y.a[i]) return x.a[i] < y.a[i] ? -1 : 1;
    return 0;
}
static bool operator<(const Big& x, const Big& y) { return cmp(x, y) < 0; }
static Big add(const Big& x, const Big& y) {
    Big r; u64 k = 0; for (size_t i = 0; i < std::max(x.a.size(), y.a.size()) || k; i++) { if (i < x.a.size()) k += x.a[i]; if (i < y.a.size()) k += y.a[i]; r.a.push_back((u32)k); k >>= 32; }
    r.trim(); return r;
}
static Big mul(const Big& x, const Big& y) {
    Big r; r.a.assign(x.a.size() + y.a.size(), 0);
    for (size_t i = 0; i < x.a.size(); i++) { u64 k = 0; for (size_t j = 0; j < y.a.size() || k; j++) { k += r.a[i + j]; if (j < y.a.size()) k += (u64)x.a[i] * y.a[j]; r.a[i + j] = (u32)k; k >>= 32; } }
    r.trim(); return r;
}
static long addBack = 0;                       // how often the rare "add back" step ran (selftest only)
static void divmod(const Big& x, const Big& y, Big& q, Big& r) {   // x = q*y + r, 0 <= r < y, y > 0  (Knuth, algorithm D)
    if (y.zero()) { fprintf(stderr, "division by zero\n"); exit(2); }
    if (cmp(x, y) < 0) { r = x; q = Big(); return; }
    if (y.a.size() == 1) { u64 k = 0, d = y.a[0]; Big t; t.a.assign(x.a.size(), 0); for (size_t i = x.a.size(); i-- > 0;) { k = (k << 32) | x.a[i]; t.a[i] = (u32)(k / d); k %= d; } t.trim(); q = t; r = Big((u32)k); return; }
    int s = __builtin_clz(y.a.back()); size_t n = y.a.size(), m = x.a.size() - n;
    std::vector<u32> u(x.a.size() + 1, 0), v(n);
    for (size_t i = 0; i < x.a.size(); i++) { u64 w = (u64)x.a[i] << s; u[i] |= (u32)w; u[i + 1] = (u32)(w >> 32); }
    { u64 c = 0; for (size_t i = 0; i < n; i++) { u64 w = ((u64)y.a[i] << s) | c; v[i] = (u32)w; c = w >> 32; } }
    Big t; t.a.assign(m + 1, 0); const u64 B = (u64)1 << 32;
    for (size_t j = m + 1; j-- > 0;) {
        u64 num = ((u64)u[j + n] << 32) | u[j + n - 1], qh = num / v[n - 1], rh = num % v[n - 1];
        while (qh >= B || qh * v[n - 2] > ((rh << 32) | u[j + n - 2])) { qh--; rh += v[n - 1]; if (rh >= B) break; }
        int64_t bor = 0; u64 k = 0;
        for (size_t i = 0; i < n; i++) { k += qh * v[i]; int64_t w = (int64_t)u[i + j] - (int64_t)(u32)k + bor; u[i + j] = (u32)w; bor = w >> 32; k >>= 32; }
        int64_t w = (int64_t)u[j + n] - (int64_t)k + bor; u[j + n] = (u32)w;
        if (w < 0) { addBack++; qh--; u64 c = 0; for (size_t i = 0; i < n; i++) { c += (u64)u[i + j] + v[i]; u[i + j] = (u32)c; c >>= 32; } u[j + n] += (u32)c; }
        t.a[j] = (u32)qh;
    }
    t.trim(); Big z; z.a.assign(n, 0);
    for (size_t i = 0; i < n; i++) z.a[i] = (u32)((((u64)u[i + 1] << 32 | u[i]) >> s));
    z.trim(); q = t; r = z;
}
static Big mod(const Big& x, const Big& y) { Big q, r; divmod(x, y, q, r); return r; }
static Big quo(const Big& x, const Big& y) { Big q, r; divmod(x, y, q, r); if (!r.zero()) { fprintf(stderr, "inexact division\n"); exit(2); } return q; }
static Big gcd(Big x, Big y) { while (!y.zero()) { Big t = mod(x, y); x = y; y = t; } return x; }
static bool parse(const std::string& s, Big& v) { v = Big(); for (char c : s) { if (c < '0' || c > '9') return false; v.muladd(10, (u32)(c - '0')); } return !s.empty(); }
// --selftest: division on operands made of extreme limbs (they reach the rare correction branches of algorithm D, which random
// input practically never does).  x = q*y + r with r < y determines q and r, so each test is conclusive.
static int selftest() {
    const u32 e[] = {0u, 1u, 2u, 0x7fffffffu, 0x80000000u, 0x80000001u, 0xfffffffeu, 0xffffffffu}; u64 x = 88172645463325252ULL; long n = 0;
    auto rnd = [&]() { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x; };
    auto test = [&](Big a, Big b) { a.trim(); b.trim(); if (b.zero()) return true; Big q, r; divmod(a, b, q, r); n++; return cmp(r, b) < 0 && cmp(add(mul(q, b), r), a) == 0; };
    for (int c = 0; c < 8 * 8 * 8 * 8 * 8 * 8; c++) { Big a, b; int k = c; for (int i = 0; i < 4; i++) { a.a.push_back(e[k % 8]); k /= 8; } for (int i = 0; i < 2; i++) { b.a.push_back(e[k % 8]); k /= 8; } if (!test(a, b)) return 1; }
    for (int c = 0; c < 3000000; c++) { Big a, b; int la = 1 + rnd() % 12, lb = 1 + rnd() % 8; for (int i = 0; i < la; i++) a.a.push_back(rnd() % 3 ? e[rnd() % 8] : (u32)(rnd() >> 16)); for (int i = 0; i < lb; i++) b.a.push_back(rnd() % 3 ? e[rnd() % 8] : (u32)(rnd() >> 16)); if (!test(a, b)) return 1; }
    printf("selftest: %ld divisions correct, correction branch taken %ld times\n", n, addBack); return addBack > 0 ? 0 : 1;
}
int main(int argc, char** argv) {
    if (argc == 2 && !strcmp(argv[1], "--selftest")) { int r = selftest(); if (r) printf("selftest FAILED\n"); return r; }
    const char* file = nullptr; size_t K = 0; bool quiet = false;
    for (int i = 1; i < argc; i++) { if (!strcmp(argv[i], "-q")) quiet = true; else if (!file) file = argv[i]; else K = strtoul(argv[i], nullptr, 10); }
    if (!file) { fprintf(stderr, "usage: verify_antichain FILE [SIZE] [-q]\n"); return 2; }
    std::ifstream f(file); if (!f) { fprintf(stderr, "cannot read %s\n", file); return 2; }
    std::string line; int ln = 0; long good = 0, bad = 0; std::set<std::vector<Big>> seen;
    while (std::getline(f, line)) {
        ++ln; std::istringstream is(line); std::string tok; std::vector<Big> T; bool ok = true; const char* why = "ok";
        while (is >> tok) { Big v; if (!parse(tok, v)) { ok = false; why = "not a list of positive integers"; } T.push_back(v); }
        if (T.empty()) continue;
        std::sort(T.begin(), T.end());
        if (ok && K && T.size() != K) { ok = false; why = "wrong number of elements"; }
        if (ok && T[0] < Big(2)) { ok = false; why = "element < 2"; }
        for (size_t i = 1; i < T.size() && ok; i++) if (cmp(T[i], T[i - 1]) == 0) { ok = false; why = "repeated element"; }
        for (size_t i = 0; i < T.size() && ok; i++) for (size_t j = i + 1; j < T.size(); j++) if (mod(T[j], T[i]).zero()) { ok = false; why = "one element divides another"; break; }
        if (ok) { Big L(1), s; for (const Big& n : T) L = mul(L, quo(n, gcd(L, n)));
                  for (const Big& n : T) s = add(s, quo(L, n));
                  if (cmp(s, L) != 0) { ok = false; why = "sum != 1"; } }
        if (ok && !seen.insert(T).second) { ok = false; why = "the same set occurs on an earlier line"; }
        if (!ok || !quiet) printf("line %d: |T| = %zu : %s\n", ln, T.size(), ok ? "antichain, sum of reciprocals == 1  [OK]" : why);
        (ok ? good : bad)++;
    }
    printf("%ld distinct valid sets, %ld invalid lines\n", good, bad);
    bool all = bad == 0 && good > 0; printf(all ? "ALL OK\n" : "FAILURE\n"); return all ? 0 : 1;
}
