#pragma once
// The generator's prime-power model. Only an omitted denominator is assigned 1.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Int = int64_t;
constexpr Int C = Int(1) << 40, INF = Int(1) << 60;

inline double rc(Int x) { return double(x) / C; }

inline double now() {
    using clock = chrono::steady_clock;
    static const auto begin = clock::now();
    return chrono::duration<double>(clock::now() - begin).count();
}

inline int inv(int a, int mod) {
    int x = 1, y = 0, b = mod;
    while (b) {
        int k = a / b;
        a -= k * b;
        x -= k * y;
        swap(a, b);
        swap(x, y);
    }
    if (a != 1) {
        throw logic_error("no inverse");
    }
    return (x + mod) % mod;
}

// Model indices are zero-based. An edge is a denominator shared by blocks
// i and j, a link is its occurrence in a block, and an item is private.
// c is floor(2^40 * N / x) and a is the local residue contribution.
struct Edge {
    int x, i, j;
    Int c;
};

struct Link {
    int k, a;
};

struct Item {
    int x, a, m;
    Int c;
    size_t off;
};

struct Block {
    // L and M are the largest powers of p at most B and N. The modulus
    // for the shared decisions is m. The full local modulus is M/L.
    int p, L, M, m, s;
    vector<Link> g;
    vector<Item> u;
    // f[r] is the cheapest private completion given shared residue r.
    vector<Int> f;
    vector<int> forced;

    // At high powers we can discard a digit as soon as no later
    // denominator can change it. The bottom m states are kept for shared edges.
    vector<Int> table() const {
        size_t sz = 3 * (M / L);
        for (auto &t : u) {
            sz += t.m;
        }
        vector<Int> dp(sz);
        int R = M / L;
        auto w = dp.data();
        fill(w, w + R, INF);
        w[(R - s) % R] = 0;
        auto shrink = [&]() {
            auto v = w + R;
            R /= p;
            for (int i = 0; i < R; i++) {
                v[i] = w[i * p];
            }
            w = v;
        };
        for (auto &y : u) {
            while (R > y.m) {
                shrink();
            }
            assert(y.off == size_t(w - dp.data()));
            auto v = w + R;
            for (int j = 0; j < y.a; j++) {
                v[j] = min(w[j], w[j + R - y.a] + y.c);
            }
            for (int j = y.a; j < R; j++) {
                v[j] = min(w[j], w[j - y.a] + y.c);
            }
            w = v;
        }
        while (R > m) {
            shrink();
        }
        dp.resize((w - dp.data()) + m);
        return dp;
    }

    void init(int N, int B, int prime, const vector<int> &id) {
        p = prime;
        L = M = m = 1;
        s = 0;
        while (L <= B / p) {
            L *= p;
        }
        while (M <= N / p) {
            M *= p;
        }
        // Every nonempty subset of 1, 1/2, ..., 1/9 has numerator in [1,7129]
        // after multiplying by 2520. It cannot be zero modulo this p.
        if (p > N / 10 && p > 7129) {
            f = {0};
            for (int x = p; x <= N; x += p) {
                forced.push_back(x);
                f[0] += Int(N) * C / x;
            }
            return;
        }
        for (int q = M; q > L; q /= p) {
            for (int x = q; x <= N; x += q) {
                if (x / q % p && id[x] >= 0) {
                    m = max(m, q / L);
                }
            }
        }
        size_t pos = 0;
        int R = M / L;
        for (int q = M; q > L; q /= p) {
            int z = max(m, q / L);
            while (R > z) {
                pos += R;
                R /= p;
            }
            for (int x = q; x <= N; x += q) {
                if ((x / q) % p) {
                    int a = inv(x / q % (q / L), q / L);
                    s = (s + (M / q) * a) % (M / L);
                    a *= z / (q / L);
                    int k = id[x];
                    if (k < 0) {
                        u.push_back({x, a, z, Int(N) * C / x, pos});
                        pos += z;
                    } else {
                        g.push_back({k, a});
                    }
                }
            }
        }
        auto dp = table();
        auto w = dp.data() + dp.size() - m;
        f.resize(m);
        for (int j = 0; j < m; j++) {
            f[j] = w[j ? m - j : 0];
        }
        if (*max_element(f.begin(), f.end()) >= INF) {
            throw logic_error("empty state");
        }
    }

    // Visit all choices for this block costing at most lim, with the stated
    // residue contributed by shared denominators. 'false' from add stops early.
    template <class F> void enumerate(int res, Int lim, F add) const {
        if (lim < f[res]) {
            return;
        }
        if (!forced.empty()) {
            add(f[0], forced);
            return;
        }
        auto dp = table();
        vector<int> a;
        auto dfs = [&](auto &&self, int j, int r, int m0, Int cost) -> bool {
            while (j >= 0) {
                const auto &y = u[j];
                --j;
                r *= y.m / m0;
                m0 = y.m;
                auto w = dp.data() + y.off;
                int r1 = r - y.a;
                if (r1 < 0) {
                    r1 += m0;
                }
                bool no = w[r] <= lim - cost, yes = w[r1] <= lim - cost - y.c;
                if (no && yes) {
                    size_t len = a.size();
                    a.push_back(y.x);
                    if (!self(self, j, r1, m0, cost + y.c)) {
                        return false;
                    }
                    a.resize(len);
                } else if (yes) {
                    a.push_back(y.x);
                    r = r1;
                    cost += y.c;
                } else if (!no) {
                    throw logic_error("bad state");
                }
            }
            return add(cost, a);
        };
        dfs(dfs, int(u.size()) - 1, res ? m - res : 0, m, 0);
    }
};

inline int parse_target(const string &arg) {
    if (arg == "10") {
        return 10;
    }
    if (arg == "11") {
        return 11;
    }
    throw invalid_argument("target must be 10 or 11");
}

struct World {
    int N, n, B;
    vector<Edge> ed;
    vector<Block> bl;
    vector<int> active, sm;
    Int D = 0, base = 0;

    World(int N, int n, int B) : N(N), n(n), B(B) {
        if (N < 1 || N > 61000 || B < 1 || B > 41 || n < 1 || n > 11 ||
            1LL * (B + 1) * (B + 1) * (B + 1) <= N) {
            throw invalid_argument("outside the range of this implementation");
        }
        // A feasible omitted set has total weight in [D-N,D].
        D = N * (1 - C * n);
        vector<int> primes, prime(N + 1), id(N + 1, -1), a(N + 1, -1), b(N + 1, -1);
        for (int p = 2; p <= N; p++) {
            if (!prime[p]) {
                for (int x = p; x <= N; x += p) {
                    prime[x] = p;
                }
                // A denominator contributes at p exactly when divisible by the
                // first power of p above B. Three such coprime powers exceed N.
                int q = 1;
                while (q <= B) {
                    q *= p;
                }
                if (q > N) {
                    continue;
                }
                int i = int(primes.size());
                primes.push_back(p);
                for (int x = q; x <= N; x += q) {
                    if (a[x] < 0) {
                        a[x] = i;
                    } else {
                        assert(b[x] < 0);
                        b[x] = i;
                    }
                }
            }
        }
        for (int x = 1; x <= N; x++) {
            Int c = C * N / x;
            D += c;
            if (b[x] >= 0) {
                id[x] = int(ed.size());
                ed.push_back({x, a[x], b[x], c});
            } else if (a[x] < 0) {
                sm.push_back(x);
            }
        }
        bl.resize(primes.size());
        for (int i = 0; i < int(bl.size()); i++) {
            auto &t = bl[i];
            t.init(N, B, primes[i], id);
            if (!t.g.empty()) {
                active.push_back(i);
            } else {
                base += t.f[0];
            }
        }
    }

    vector<int> residuals(const vector<int> &take) const {
        vector<int> R(bl.size());
        for (int i : active) {
            for (auto &e : bl[i].g) {
                if (take[e.k]) {
                    R[i] += e.a;
                }
            }
            R[i] %= bl[i].m;
        }
        return R;
    }

    Int eval(const vector<int> &take) const {
        auto R = residuals(take);
        Int val = base;
        for (size_t i = 0; i < ed.size(); i++) {
            if (take[i]) {
                val += ed[i].c;
            }
        }
        for (int i : active) {
            val += bl[i].f[R[i]];
        }
        return val;
    }
};
