// verify_crt.cpp -- second C++ verifier, by a different method: no fractions, no gcd/lcm, no big-integer products, no floating point.
// Each non-empty input line is a set T = {t_1, ..., t_K}.  Let P = prod t_i and N = sum_i P/t_i - P (an integer).  Then
//     sum 1/t_i = 1   <=>   N = 0,      and   |N| < K*P.
// N is computed modulo distinct primes p_j with 2^60 < p_j < 2^61 (each proved prime by deterministic Miller-Rabin) by
//     B <- B*t + A,   A <- A*t        (A = product, B = sum of the co-products;  N = B - A at the end),
// reading t mod p_j directly from the decimal digits.  If N = 0 (mod p_j) for m primes with 2^(60 m) > K*P, then N = 0.
// The number m is taken from the exact bit lengths of the t_i, so the test is a proof, not a probabilistic check.
// Divisibility is tested for every pair with 256-bit remainders; a number with more than 76 digits (10^76 < 2^256) is rejected.
//   g++ -O2 -o verify_crt verify_crt.cpp && ./verify_crt solutions_min.txt 43
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <fstream>
#include <set>
#include <map>
#include <algorithm>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mul(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 pw(u64 a, u64 e, u64 m) { u64 r = 1; a %= m; while (e) { if (e & 1) r = mul(r, a, m); a = mul(a, a, m); e >>= 1; } return r; }
static bool isPrime(u64 n) {                   // the first 12 primes as bases are a proof for n < 3.3*10^24
    for (u64 p : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) if (n % p == 0) return n == p;
    u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    for (u64 a : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
        u64 x = pw(a, d, n); if (x == 1 || x == n - 1) continue;
        bool comp = true; for (int i = 1; i < s && comp; i++) { x = mul(x, x, n); if (x == n - 1) comp = false; }
        if (comp) return false; }
    return true;
}
struct W { u128 h, l; bool operator<(const W& o) const { return h < o.h || (h == o.h && l < o.l); } bool operator==(const W& o) const { return h == o.h && l == o.l; } };
static W sub(W a, W b) { W r; r.l = a.l - b.l; r.h = a.h - b.h - (a.l < b.l ? 1 : 0); return r; }
static W add(W a, W b) { W r; r.l = a.l + b.l; r.h = a.h + b.h + (r.l < a.l ? 1 : 0); return r; }
static W shl(W a) { W r; r.h = (a.h << 1) | (a.l >> 127); r.l = a.l << 1; return r; }
static W x10(W a) { W d = shl(a); return add(shl(shl(d)), d); }
static int bits(W x) { int b = 0; while (x.h || x.l) { b++; x.l = (x.l >> 1) | (x.h << 127); x.h >>= 1; } return b; }
static bool divides(W a, W b) {                // a | b, for a >= 1; shift-subtract, all shifts stay below the length of b
    if (!a.h && !b.h) return b.l % a.l == 0;
    if (b < a) return !b.h && !b.l;
    std::vector<W> m(1, a); int s = bits(b) - bits(a); for (int i = 0; i < s; i++) m.push_back(shl(m.back()));
    for (int i = s; i >= 0; i--) if (!(b < m[i])) b = sub(b, m[i]);
    return !b.h && !b.l;
}
int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: verify_crt FILE SIZE\n"); return 2; }
    size_t K = strtoul(argv[2], nullptr, 10); if (K < 1 || K > 127) { fprintf(stderr, "SIZE must be 1..127\n"); return 2; }
    std::vector<u64> ps; for (u64 q = (1ULL << 61) - 1; ps.size() < 600; q -= 2) if (isPrime(q)) ps.push_back(q);
    std::ifstream f(argv[1], std::ios::binary); if (!f) { fprintf(stderr, "cannot read %s\n", argv[1]); return 2; }
    std::string line; long ln = 0; std::map<std::string, long> tally; std::set<std::vector<W>> seen;
    int maxbits = 0, maxprimes = 0; size_t maxdig = 0;
    while (std::getline(f, line)) {
        ++ln; std::vector<std::string> tk; std::string cur, why; bool bad = false;
        for (char c : line + " ") { if (c == ' ' || c == '\t' || c == '\r') { if (!cur.empty()) tk.push_back(cur); cur.clear(); } else if (c >= '0' && c <= '9') cur += c; else bad = true; }
        if (tk.empty() && !bad) continue;
        std::vector<W> T;
        if (bad) why = "not a list of positive integers"; else if (tk.size() != K) why = "wrong number of elements";
        for (size_t i = 0; i < tk.size() && why.empty(); i++) {
            maxdig = std::max(maxdig, tk[i].size()); if (tk[i].size() > 76) { why = "number with more than 76 digits"; break; }
            W v{0, 0}; for (char c : tk[i]) v = add(x10(v), W{0, (u128)(c - '0')}); T.push_back(v); if (v < W{0, 2}) why = "element < 2"; }
        if (why.empty()) { std::sort(T.begin(), T.end());
            for (size_t i = 0; i < K && why.empty(); i++) for (size_t j = i + 1; j < K; j++) if (divides(T[i], T[j])) { why = T[i] == T[j] ? "repeated element" : "one element divides another"; break; } }
        if (why.empty()) {
            int pb = 0; for (W t : T) pb += bits(t);        // P < 2^pb, K < 2^7, p_j > 2^60:  60 m > pb + 7 gives prod p_j > K*P
            size_t m = (size_t)(pb + 7) / 60 + 1;
            if (m > ps.size()) why = "too large for the prime table";
            else { maxbits = std::max(maxbits, pb); maxprimes = std::max(maxprimes, (int)m); }
            for (size_t j = 0; j < m && why.empty(); j++) { u64 p = ps[j], A = 1, B = 0;
                for (const std::string& s : tk) { u64 t = 0; for (char c : s) t = (u64)(((u128)t * 10 + (u64)(c - '0')) % p); B = (u64)(((u128)B * t + A) % p); A = mul(A, t, p); }
                if (A != B) why = "sum != 1"; } }
        if (why.empty() && !seen.insert(T).second) why = "the same set occurs on an earlier line";
        if (!why.empty()) printf("line %ld: %s\n", ln, why.c_str());
        tally[why]++;
    }
    long good = tally[""], badn = 0; for (auto& x : tally) if (!x.first.empty()) badn += x.second;
    printf("%ld distinct valid sets of size %zu, %ld invalid lines (longest number: %zu digits; product < 2^%d; up to %d primes)\n", good, K, badn, maxdig, maxbits, maxprimes);
    bool all = badn == 0 && good > 0; printf(all ? "ALL OK\n" : "FAILURE\n"); return all ? 0 : 1;
}
