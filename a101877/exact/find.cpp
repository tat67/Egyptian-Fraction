// Constructs one witness for each upper bound. The belief propagation
// step is a heuristic. Only the final exact identities need to be trusted.
#include "model.hpp"
#include <fstream>
#include <iostream>
#include <random>

// Sum-product messages on the graph whose vertices are the prime blocks.
// prob[k] estimates the probability of omitting shared denominator k.
struct Bp {
    const World &w;
    vector<double> a, b, ga, gb, prob, bias, buf, rev, temp;
    vector<int> fix;

    struct Var {
        int k, t;
        double h;
    };

    vector<Var> o;
    double beta, err, limit = 144;

    Bp(const World &w)
        : w(w), a(w.ed.size()), b(a), ga(a), gb(b), prob(a), bias(a), buf(), rev(w.N + 1),
          temp(rev), fix(a.size(), -1) {
        size_t sz = 0;
        int l = 0;
        for (int i : w.active) {
            auto &t = w.bl[i];
            sz = max(sz, (t.g.size() + 1) * t.m);
            l = max(l, int(t.g.size()));
        }
        buf.resize(sz);
        o.resize(l);
    }

    // Forward and backward sum-product tables. A negative field reverses
    // the local 0/1 convention so the exponential never exceeds 1.
    void solve(int i) {
        auto &t = w.bl[i];
        int m = t.m;
        int r = 0, n = 0;
        for (auto &v : t.g) {
            int k = v.k;
            auto &e = w.ed[k];
            if (fix[k] >= 0) {
                if (fix[k]) {
                    r += v.a;
                }
                continue;
            }
            double c = rc(e.c) + bias[k] + (i == e.i ? b[k] : a[k]);
            if (c < 0) {
                r += v.a;
            }
            if (abs(c) * beta < limit) {
                o[n++] = {k, c < 0 ? m - v.a : v.a, c};
            } else {
                (i == e.i ? ga[k] : gb[k]) = 0;
            }
        }
        r %= m;
        if (!n) {
            return;
        }
        auto u = buf.data();
        fill(u, u + m, 0.);
        u[r] = 1.;
        for (int h = 0; h < n; h++) {
            auto &v = o[h];
            int j = v.t;
            double z = exp(-abs(v.h) * beta);
            auto s = u + m;
            for (int k = 0; k < j; k++) {
                s[k] = u[k] + z * u[k + m - j];
            }
            for (int k = j; k < m; k++) {
                s[k] = u[k] + z * u[k - j];
            }
            u = s;
        }
        auto y = rev.data(), z = temp.data();

        Int lo = *min_element(t.f.begin(), t.f.end());
        for (int j = 0; j < m; j++) {
            y[j] = exp(-min(700., beta * rc(t.f[j] - lo)));
        }

        for (int h = n - 1; h >= 0; h--) {
            auto &v = o[h];
            int j = v.t;
            double d = exp(-abs(v.h) * beta);
            double w0 = 0, w1 = 0;
            u -= m;
            for (int k = 0; k < m - j; k++) {
                w0 += u[k] * y[k];
                w1 += u[k] * y[k + j];
                z[k] = y[k] + d * y[k + j];
            }
            for (int k = m - j; k < m; k++) {
                w0 += u[k] * y[k];
                w1 += u[k] * y[k + j - m];
                z[k] = y[k] + d * y[k + j - m];
            }
            swap(y, z);
            int k = v.k;
            double d0 = (log(max(1.e-300, w0)) - log(max(1.e-300, w1))) / beta;
            (i == w.ed[k].i ? ga[k] : gb[k]) = (v.h < 0 ? -d0 : d0);
        }
    }

    double step(double damp) {
        err = 0;
        for (int i : w.active) {
            solve(i);
        }
        for (int k = 0; k < (int)w.ed.size(); k++) {
            auto &e = w.ed[k];
            double cc = rc(e.c) + bias[k];
            if (fix[k] >= 0) {
                prob[k] = fix[k];
                continue;
            }
            double c = cc + a[k] + b[k];
            double zz = exp(-abs(c) * beta);
            prob[k] = (c < 0 ? 1. : zz) / (1. + zz);

            err = max(err, max(abs(ga[k] - a[k]), abs(gb[k] - b[k])));
            a[k] += damp * (ga[k] - a[k]);
            b[k] += damp * (gb[k] - b[k]);
        }
        return err;
    }

    void run(double heat, int rounds, double damp = .4, double eps = 1.e-5) {
        beta = heat;
        int it = 0;
        for (; it < rounds; it++) {
            if (step(damp) < eps) {
                break;
            }
        }
    }
};

vector<int> search_shared(const World &w, int trial) {
    const double beta = w.n == 10 ? 9. : 10.5;
    Bp bp(w);
    bp.run(beta * .7, 100);
    bp.run(beta, 130);
    bp.limit = 160;
    mt19937 rng(w.n == 10 ? 5 : 1);
    uniform_real_distribution<double> u(0., 1.);
    // Replay the successful restart. Earlier draws need no BP iterations.
    double b = 0, cutoff = 0, factor = 0;
    int remain = 0;
    for (int it = 0; it <= trial; it++) {
        b = beta * (.85 + .6 * u(rng));
        cutoff = exp(-5. - 3. * u(rng));
        double noise = it ? .07 * u(rng) : 0.;
        remain = 0;
        for (size_t k = 0; k < w.ed.size(); k++) {
            if (bp.prob[k] < cutoff || bp.prob[k] > 1. - cutoff) {
                bp.fix[k] = bp.prob[k] > .5;
                bp.bias[k] = 0;
            } else {
                bp.fix[k] = -1;
                bp.bias[k] = noise * (u(rng) - .5);
                remain++;
            }
        }
        factor = .15 + .55 * u(rng);
    }
    bool first = true;
    while (remain) {
        bp.run(b, first ? 60 : 18, .43, 1.e-4);
        first = false;
        double mx = 0;
        for (size_t k = 0; k < w.ed.size(); k++) {
            if (bp.fix[k] < 0) {
                mx = max(mx, bp.prob[k]);
            }
        }
        double t = mx >= .998 ? mx : max(.01, mx - (1. - mx) * factor);
        for (size_t k = 0; k < w.ed.size(); k++) {
            if (bp.fix[k] < 0) {
                if (bp.prob[k] < cutoff * .3 || mx < .12) {
                    bp.fix[k] = 0;
                    remain--;
                } else if (bp.prob[k] >= t - 1.e-10) {
                    bp.fix[k] = 1;
                    remain--;
                }
            }
        }
    }
    return bp.fix;
}

vector<int> load_shared(const World &w, string name) {
    ifstream f(name);
    if (!f) {
        throw runtime_error("missing file of shared omissions");
    }
    vector<int> a(w.ed.size()), key(w.N + 1, -1);
    int x;
    for (size_t k = 0; k < w.ed.size(); k++) {
        key[w.ed[k].x] = int(k);
    }
    int prev = 0;
    while (f >> ws && !f.eof()) {
        if (!(f >> x) || x <= prev || x > w.N || key[x] < 0) {
            throw runtime_error("expected increasing shared denominators");
        }
        a[key[x]] = 1;
        prev = x;
    }
    if (f.bad() || !prev) {
        throw runtime_error("unreadable or empty shared list");
    }
    return a;
}

// Every private alternative changes the omitted sum by a multiple of
// 1/L, L=lcm(1,...,B). Round the scaled reciprocal sums to that lattice.
using Wide = __int128_t;
constexpr Wide T = Wide(1) << 80;

struct Move {
    Int value;
    vector<int> toggle;
};

using Group = vector<Move>;
using Side = vector<const Group *>;
using Trace = vector<const Move *>;

struct Finish {
    const World &w;
    Int L = 1, target = 0;
    vector<Group> groups;
    vector<char> keep;

    Int units(Wide v) const {
        if (v > T / 128 || v < -T / 128) {
            throw runtime_error("outside closing range");
        }
        // The rounded result fits in int64_t. The range check above also
        // keeps the product within signed 128-bit arithmetic for B <= 39.
        return v < 0 ? -Int((-v * L + T / 2) / T) : Int((v * L + T / 2) / T);
    }

    Finish(const World &w, const vector<int> &take) : w(w), keep(w.N + 1, 1) {
        for (int j = 1; j <= w.B; j++) {
            L = lcm(L, Int(j));
        }
        if (w.B > 39 || Wide(4) * w.N * L >= T) {
            throw logic_error("insufficient precision");
        }
        auto R = w.residuals(take);
        Int d = w.D - w.eval(take);
        if (d < 0 || d > 4 * C) {
            throw runtime_error("try the saved shared selections");
        }
        Wide gap = -T * w.n;
        for (size_t k = 0; k < take.size(); k++) {
            if (take[k]) {
                keep[w.ed[k].x] = 0;
            }
        }
        for (size_t i = 0; i < w.bl.size(); i++) {
            const auto &b = w.bl[i];
            int r = R[i];
            Int opt = b.f[r];
            Wide best = 0;
            vector<int> ref;
            b.enumerate(r, opt, [&](Int, const vector<int> &v) {
                ref = v;
                for (int x : v) {
                    best += T / x;
                    keep[x] = 0;
                }
                return false;
            });
            Group g;
            if (!b.u.empty()) {
                b.enumerate(r, opt + d, [&](Int, const vector<int> &v) {
                    Wide delta = -best;
                    for (int x : v) {
                        delta += T / x;
                    }
                    Int cost = units(delta);
                    if (cost > 0) {
                        auto a = v;
                        a.insert(a.end(), ref.begin(), ref.end());
                        g.push_back({cost, move(a)});
                    }
                    return true;
                });
            }
            if (!g.empty()) {
                stable_sort(g.begin(), g.end(), [](auto &a, auto &b) { return a.value < b.value; });
                g.erase(
                    unique(g.begin(), g.end(), [](auto &a, auto &b) { return a.value == b.value; }),
                    g.end());
                groups.push_back(move(g));
            }
        }
        // Since the large prime-power residues cancel, the excess over n
        // is also a multiple of 1/L. Recover it from the retained terms.
        for (int x = 1; x <= w.N; x++) {
            if (keep[x]) {
                gap += T / x;
            }
        }
        target = units(gap);
        for (int x : w.sm) {
            if (L / x <= target) {
                groups.push_back({{L / x, {x}}});
            }
        }
        stable_sort(groups.begin(), groups.end(),
                    [](auto &a, auto &b) { return a.front().value < b.front().value; });
    }

    template <typename F> static bool enumerate(const Side &g, size_t i, Int left, F &hit) {
        if (hit(left)) {
            return true;
        }
        for (; i < g.size() && g[i]->front().value <= left; i++) {
            for (auto &x : *g[i]) {
                if (x.value > left) {
                    break;
                }
                if (enumerate(g, i + 1, left - x.value, hit)) {
                    return true;
                }
            }
        }
        return false;
    }

    static bool recover(const Side &g, size_t i, Int left, Trace &out) {
        if (!left) {
            return true;
        }
        for (; i < g.size() && g[i]->front().value <= left; i++) {
            for (auto &x : *g[i]) {
                if (x.value > left) {
                    break;
                }
                if (recover(g, i + 1, left - x.value, out)) {
                    out.push_back(&x);
                    return true;
                }
            }
        }
        return false;
    }

    bool match(int seed, double fraction, Trace &out) {
        // Limiting each half to a fraction of the target favours balanced
        // completions. Missing one here has no implications for a lower bound.
        Side sides[2];
        mt19937 rng(seed);
        int k = 0;
        for (size_t i = 0; i < groups.size(); i++) {
            if (i % 2 == 0) {
                k = rng() & 1;
            } else {
                k ^= 1;
            }
            sides[k].push_back(&groups[i]);
        }
        Int limit = Int(fraction * target), found = -1;
        constexpr size_t cap = 8000000;
        vector<Int> v;
        auto collect = [&](Int rem) {
            v.push_back(limit - rem);
            return v.size() >= cap;
        };
        enumerate(sides[0], 0, limit, collect);
        sort(v.begin(), v.end());
        size_t tested = 0;
        auto query = [&](Int rem) {
            Int want = target - limit + rem;
            if (want <= limit && binary_search(v.begin(), v.end(), want)) {
                found = want;
                return true;
            }
            return ++tested >= cap;
        };
        enumerate(sides[1], 0, limit, query);
        printf("seed %d, left %zu, right %zu, match %lld, %.3f s\n", seed, v.size(), tested,
               (long long)found, now());
        fflush(stdout);
        if (found < 0) {
            return false;
        }
        if (!recover(sides[0], 0, found, out) || !recover(sides[1], 0, target - found, out)) {
            throw logic_error("failed to reconstruct a match");
        }
        return true;
    }

    void output(const string &path, const Trace &ans) {
        for (auto t : ans) {
            for (int x : t->toggle) {
                keep[x] ^= 1;
            }
        }
        Wide delta = -T * w.n;
        int count = 0;
        for (int x = 1; x <= w.N; x++) {
            if (keep[x]) {
                delta += T / x;
                count++;
            }
        }
        if (!keep[w.N] || delta > 0 || delta < -w.N) {
            throw runtime_error("bad reconstruction");
        }
        ofstream f(path);
        bool first = true;
        for (int x = 1; x <= w.N; x++) {
            if (keep[x]) {
                if (!first) {
                    f << ',';
                }
                f << x;
                first = false;
            }
        }
        f << '\n';
        f.close();
        if (!f) {
            throw runtime_error("cannot save witness");
        }
        printf("Wrote %d denominators with maximum %d in %.3f s\n", count, w.N, now());
    }
};

int main(int argc, char **argv) {
    try {
        now();
        if (argc < 3 || argc > 4) {
            throw invalid_argument("usage: find 10|11 output.txt [shared.txt]");
        }
        int n = parse_target(argv[1]);
        World w(n == 10 ? 22795 : 60593, n, n == 10 ? 32 : 39);
        // Restart indices were selected during the search. Read saved choices
        // to bypass floating-point arithmetic in this first phase.
        vector<int> x = argc > 3 ? load_shared(w, argv[3]) : search_shared(w, n == 10 ? 26 : 89);
        printf("Fixed %zu shared choices, slack %.9f, %.3f s\n", x.size(), rc(w.D - w.eval(x)),
               now());
        fflush(stdout);
        Finish f(w, x);
        Trace rec;
        for (int seed = 1; seed <= 18; seed++) {
            if (f.match(seed, seed <= 8 ? .58 : .70, rec)) {
                f.output(argv[2], rec);
                return 0;
            }
        }
        throw runtime_error("no join found, try the saved shared selections");
    } catch (const exception &e) {
        cerr << e.what() << endl;
        return 1;
    }
}
