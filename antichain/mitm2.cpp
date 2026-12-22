// mitm2.cpp -- two-term step of more_search.py (search only; every solution is verified exactly afterwards).
// e/M = 1/x + 1/y  <=>  x = (M + u)/e, y = (M + v)/e with u*v = M^2, u < M, u = -M (mod e).
// u runs over the divisors of M^2 = prod p_i^(2 a_i) by meet in the middle; a prime with exponent > 0 in u divides x, a
// prime with exponent > 0 in v = M^2/u divides y, so both prime sets must be independent (adjacency masks adj[]).
// A pair is reported only if moreover no s in S divides x or y:  s | x  <=>  s*e | M + u  (tested with residues mod s*e).
// No floating point.  Integers: 64-bit limbs; M < 2^256, u is compared with M exactly (512-bit product).
//   g++ -O2 -shared -fPIC -o libmitm2.so mitm2.cpp
#include <cstdint>
#include <cstring>
#include <vector>
#include <unordered_map>
#include <algorithm>
typedef uint64_t u64; typedef unsigned __int128 u128;
struct N4 { u64 w[4]; };
static bool lessProd(const N4& a, const N4& b, const N4& M) {     // a*b < M ?
    u64 r[8] = {0};
    for (int i = 0; i < 4; i++) { u128 c = 0; for (int j = 0; j < 4; j++) { c += (u128)a.w[i] * b.w[j] + r[i + j]; r[i + j] = (u64)c; c >>= 64; } r[i + 4] = (u64)c; }
    for (int i = 7; i >= 4; i--) if (r[i]) return false;
    for (int i = 3; i >= 0; i--) { if (r[i] != M.w[i]) return r[i] < M.w[i]; }
    return false;
}
static bool mulSmall(N4& a, u64 m, const N4& lim) {             // a *= m; false if a >= lim afterwards (or overflow)
    u128 c = 0; for (int i = 0; i < 4; i++) { c += (u128)a.w[i] * m; a.w[i] = (u64)c; c >>= 64; }
    if (c) return false;
    for (int i = 3; i >= 0; i--) if (a.w[i] != lim.w[i]) return a.w[i] < lim.w[i];
    return false;
}
static inline u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
struct Half { std::vector<N4> u; std::vector<u64> mu, mv, nu, nv, re; std::vector<std::vector<int8_t>> ex; std::vector<std::vector<u64>> ru, rv; };
extern "C" int solve2(int k, const u64* p, const int* a, const u64* adj, u64 e, u64 Mmod_e, const u64* M4,
                      int ns, const u64* se, const u64* Mmod_se, int cap, int8_t* out, long long* stats) {
    N4 M; memcpy(M.w, M4, 32);
    std::vector<int> idx(k); for (int i = 0; i < k; i++) idx[i] = i;
    // split the primes into two halves with about equal numbers of exponent vectors
    std::sort(idx.begin(), idx.end(), [&](int x, int y) { return a[x] > a[y]; });
    std::vector<int> H[2]; u128 sz[2] = {1, 1};
    for (int i : idx) { int h = sz[0] <= sz[1] ? 0 : 1; H[h].push_back(i); sz[h] *= (u128)(2 * a[i] + 1); }
    Half hf[2];
    // per prime and exponent: p^j mod e, mod s*e
    for (int h = 0; h < 2; h++) {
        const std::vector<int>& P = H[h]; int m = P.size();
        std::vector<int8_t> ex(m, 0);
        std::vector<std::vector<u64>> tmpu(m + 1, std::vector<u64>(ns)), tmpv(m + 1, std::vector<u64>(ns));
        for (int s = 0; s < ns; s++) { tmpu[0][s] = 1 % se[s]; tmpv[0][s] = 1 % se[s]; }
        // depth-first over exponent vectors
        std::vector<N4> U(m + 1); std::vector<u64> MU(m + 1), MV(m + 1), RE(m + 1);
        U[0] = N4{{1, 0, 0, 0}}; MU[0] = MV[0] = 0; RE[0] = 1 % e;
        std::vector<int> j(m + 1, -1); int d = 0;
        while (d >= 0) {
            if (d == m) {
                u64 nu = 0, nv = 0; for (int t = 0; t < k; t++) { if (MU[d] >> t & 1) nu |= adj[t]; if (MV[d] >> t & 1) nv |= adj[t]; }
                hf[h].u.push_back(U[d]); hf[h].mu.push_back(MU[d]); hf[h].mv.push_back(MV[d]); hf[h].re.push_back(RE[d]);
                hf[h].nu.push_back(nu); hf[h].nv.push_back(nv);
                hf[h].ex.push_back(ex); hf[h].ru.push_back(tmpu[d]); hf[h].rv.push_back(tmpv[d]);
                d--; continue;
            }
            int pi = P[d]; int E2 = 2 * a[pi];
            j[d]++;
            if (j[d] > E2) { j[d] = -1; d--; continue; }
            int jj = j[d]; bool inu = jj > 0, inv = jj < E2;
            u64 bit = 1ULL << pi;
            if (inu && (adj[pi] & MU[d])) continue;
            if (inv && (adj[pi] & MV[d])) continue;
            N4 nu = U[d]; bool ok = true;
            for (int t = 0; t < jj && ok; t++) ok = mulSmall(nu, p[pi], M);
            if (!ok) { j[d] = 2 * a[pi]; continue; }            // larger exponents are larger still
            u64 re = RE[d]; for (int t = 0; t < jj; t++) re = mulmod(re, p[pi] % e, e);
            for (int s = 0; s < ns; s++) {
                u64 x = tmpu[d][s], y = tmpv[d][s], q = p[pi] % se[s];
                for (int t = 0; t < jj; t++) x = mulmod(x, q, se[s]);
                for (int t = 0; t < E2 - jj; t++) y = mulmod(y, q, se[s]);
                tmpu[d + 1][s] = x; tmpv[d + 1][s] = y;
            }
            ex[d] = (int8_t)jj; U[d + 1] = nu; MU[d + 1] = MU[d] | (inu ? bit : 0); MV[d + 1] = MV[d] | (inv ? bit : 0); RE[d + 1] = re;
            d++; j[d] = -1;
        }
    }
    // join on the residue mod e
    u64 target = (e - Mmod_e % e) % e;
    std::unordered_map<u64, std::vector<int>> byres;
    for (size_t i = 0; i < hf[1].u.size(); i++) byres[hf[1].re[i]].push_back((int)i);
    long long cand = 0, found = 0;
    auto inv = [&](u64 x) -> u64 {  // inverse mod e (x coprime to e)
        long long t = 0, nt = 1; u128 r = e, nr = x % e;
        while (nr) { u128 q = r / nr; long long tt = t - (long long)q * nt; t = nt; nt = tt; u128 rr = r - q * nr; r = nr; nr = rr; }
        if (t < 0) t += (long long)e; return (u64)t; };
    for (size_t i = 0; i < hf[0].u.size() && found < cap; i++) {
        u64 need = e > 1 ? mulmod(target, inv(hf[0].re[i]), e) : 0;
        auto it = byres.find(need); if (it == byres.end()) continue;
        for (int jx : it->second) {
            if ((hf[0].nu[i] & hf[1].mu[jx]) || (hf[0].nv[i] & hf[1].mv[jx])) continue;
            if (!lessProd(hf[0].u[i], hf[1].u[jx], M)) continue;
            cand++;
            bool ok = true;
            for (int s = 0; s < ns && ok; s++) {
                u64 uu = mulmod(hf[0].ru[i][s], hf[1].ru[jx][s], se[s]), vv = mulmod(hf[0].rv[i][s], hf[1].rv[jx][s], se[s]);
                if ((Mmod_se[s] + uu) % se[s] == 0 || (Mmod_se[s] + vv) % se[s] == 0) ok = false;
            }
            if (!ok) continue;
            int8_t* o = out + (size_t)found * k;
            for (int t = 0; t < (int)H[0].size(); t++) o[H[0][t]] = hf[0].ex[i][t];
            for (int t = 0; t < (int)H[1].size(); t++) o[H[1][t]] = hf[1].ex[jx][t];
            if (++found >= cap) break;
        }
    }
    stats[0] = (long long)hf[0].u.size(); stats[1] = (long long)hf[1].u.size(); stats[2] = cand; stats[3] = found;
    return (int)found;
}
