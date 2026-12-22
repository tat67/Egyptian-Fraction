// Generates a proof transcript. Run check.cpp separately to certify it.
// Prices and branch selection use floating point heuristics. Every record
// can be replayed with integers alone.
#include "model.hpp"
#include <climits>
#include <iostream>
using Cost = int;
// The first endpoint's price stays on a grid. The second gets the
// exact remainder. This cuts the size of the transcript.
constexpr int grid = 512;

int quant(double x) { return int(round(x / grid)) * grid; }

constexpr int CS = 1 << 20;
constexpr Int Q = C / CS;

double scaled(Int x) { return double(x) / CS; }

struct Transcript {
    FILE *file;
    vector<Cost> last;
    long long records = 0;

    Transcript(const World &w, const string &path)
        : file(fopen(path.c_str(), "wb")), last(w.ed.size()) {
        if (!file) {
            throw runtime_error("cannot open output");
        }
        fputs("AE2", file);
        put(w.N);
    }

    void put(uint32_t x) {
        while (x >= 128) {
            putc(128 | (x & 127), file);
            x >>= 7;
        }
        putc(x, file);
    }

    void emit(int op, const vector<int> &free, const vector<Cost> &lam) {
        records++;
        putc(op, file);
        // The checker derives the free indices in the same order, so only
        // signed differences from the previous recorded prices are needed.
        for (int k : free) {
            Int delta = Int(lam[2 * k]) - last[k];
            if (delta % grid) {
                throw logic_error("unaligned price");
            }
            Int x = delta / grid;
            put(uint32_t(x < 0 ? -2 * x - 1 : 2 * x));
            last[k] = lam[2 * k];
        }
    }

    void branch(int k) {
        putc('B', file);
        put(k);
    }

    void endcase() { putc('E', file); }

    void close() {
        bool failed = ferror(file);
        if (fclose(file) != 0) {
            failed = true;
        }
        file = nullptr;
        if (failed) {
            throw runtime_error("proof write failed");
        }
    }

    ~Transcript() {
        if (file) {
            fclose(file);
        }
    }
};

struct Arc {
    int h, a;
};

struct NodeData {
    int m;
    vector<Arc> arc;
    vector<Cost> f;
    vector<Cost> pre;

    Cost val = 0;

    Cost *data() {
        size_t need = size_t(m) * (arc.size() + 1);
        if (pre.size() < need) {
            pre.resize(need);
        }
        return pre.data();
    }

    // Prefix min-plus DP. f is the minimum cost of completing a local residue.
    static inline void advance(Cost *__restrict u, const Cost *__restrict t, int m, int a, Cost c) {
        for (int r = 0; r < m - a; r++) {
            u[r] = min(t[r], t[r + a] + c);
        }
        for (int r = m - a; r < m; r++) {
            u[r] = min(t[r], t[r + a - m] + c);
        }
    }

    Cost solve(const vector<Cost> &lambda, vector<char> &used) {
        if (arc.empty()) {
            return val = f[0];
        }
        auto z = data();
        copy(f.begin(), f.end(), z);
        int R = m;
        for (auto &e : arc) {
            advance(z + R, z, R, e.a, lambda[e.h]);
            z += R;
        }
        val = z[0];
        int r = 0;
        for (int j = int(arc.size()) - 1; j >= 0; j--) {
            auto &e = arc[j];
            used[e.h] = z[r] < z[r - R];
            z -= R;
            r += used[e.h] * e.a;
            r -= R * (r >= R);
        }
        return val;
    }

    void marg(const vector<Cost> &lambda, vector<Cost> &diff, vector<Cost> &work) {
        if (arc.empty()) {
            return;
        }
        auto z = data() + m * arc.size();
        auto y = work.data(), v = y + m;
        fill(y, y + m, INT_MAX / 2);
        y[0] = 0;
        int R = m;
        for (int j = int(arc.size()) - 1; j >= 0; j--) {
            auto &e = arc[j];
            int a = e.a;
            z -= R;
            Cost no = INT_MAX, yes = INT_MAX;
            for (int r = 0; r < R - a; r++) {
                no = min(no, z[r] + y[r]);
                yes = min(yes, z[r + a] + y[r]);
            }
            for (int r = R - a; r < R; r++) {
                no = min(no, z[r] + y[r]);
                yes = min(yes, z[r + a - R] + y[r]);
            }
            Cost c = lambda[e.h];
            yes += c;
            assert(min(no, yes) == val);
            diff[e.h] = yes - no;
            advance(v, y, R, R - a, c);
            swap(v, y);
        }
    }
};
// At one branch, solve the two copies of every free shared variable
// independently. The sum of the two signed local charges is fixed.
struct Prox;

struct Search {
    const World &w;
    Transcript proof;
    vector<NodeData> d, core;
    vector<Cost> cost, lam, diff, work;
    vector<int> free, front, stack, list;
    vector<signed char> fixed;
    vector<char> used, act;
    vector<double> freq, corr, tmp;
    Int B, budget, rem;
    int K;
    long long nodes = 0, rounds = 0, fixes = 0, leaves = 0;
    static constexpr double width = .09, rho = .07;
    static constexpr int cycles = 3, stages = 4, inner = 8, sep = 9;
    double done = 0;

    Search(const World &w, const string &path) : w(w), proof(w, path), K(int(w.ed.size())) {
        act.resize(K);
        corr.resize(2 * K);
        tmp.resize(2 * K);
        cost.resize(K);
        lam.resize(K * 2);
        diff.resize(K * 2);
        fixed.resize(K, -1);
        used.resize(K * 2);
        work.resize(2 * w.N + 4);
        freq.resize(K);
        if (w.D < w.base) {
            throw logic_error("isolated primes already exceed budget");
        }
        B = (w.D - w.base) / Q;
        for (int k = 0; k < K; k++) {
            auto &e = w.ed[k];
            cost[k] = e.c / Q;
            int h = 2 * k + (w.bl[e.i].m > w.bl[e.j].m);
            lam[h] = min(CS, cost[k]) / 5;
            lam[h ^ 1] = cost[k] - lam[h];
            lam[2 * k] = quant(lam[2 * k]);
            lam[2 * k + 1] = cost[k] - lam[2 * k];
        }
        prepare();
    }

    // Absorb fixed bits into private residue offsets and subtract a
    // constant from each remaining table to keep local costs small.
    void prepare() {
        d.clear();
        budget = B;
        free.clear();
        for (int k = 0; k < K; k++) {
            if (fixed[k] < 0) {
                free.push_back(k);
            } else if (fixed[k]) {
                budget -= cost[k];
            }
        }
        for (int i : w.active) {
            auto &t = w.bl[i];
            int r = 0;
            NodeData b;
            b.m = t.m;
            b.arc.reserve(t.g.size());
            b.f.reserve(t.m);
            for (auto &x : t.g) {
                int k = x.k;
                if (fixed[k] < 0) {
                    b.arc.push_back({2 * k + (w.ed[k].j == i), x.a});
                } else if (fixed[k]) {
                    r += x.a;
                }
            }
            if (b.arc.empty()) {
                budget -= t.f[r % t.m] / Q;
            } else {
                Int lo = *min_element(t.f.begin(), t.f.end());
                budget -= lo / Q;
                for (int j = 0; j < t.m; j++) {
                    b.f.push_back(Cost(t.f[(r + j) % t.m] / Q - lo / Q));
                }
                d.push_back(move(b));
            }
        }
    }

    Int solve() {
        Int rem = budget;
        for (auto &b : d) {
            rem -= b.solve(lam, used);
        }
        return rem;
    }

    int conflicts() {
        int miss = 0;
        for (auto k : free) {
            miss += used[2 * k] != used[2 * k + 1];
        }
        return miss;
    }

    // A deflected subgradient changes the charge on an edge according
    // to the disagreement between its endpoint minimizers.
    void initialize(int steps, double target, double alpha) {
        vector<Cost> inc = lam;
        Int best = INT64_MAX;
        int last = 0;
        vector<double> v(K);
        double s2 = 0;
        auto move = [&](int k, int delta) {
            lam[2 * k] += delta;
            lam[2 * k + 1] -= delta;
        };
        for (int it = 0; it < steps; it++) {
            Int gap = solve();
            int n = conflicts();
            bool better = gap < best;
            if (better) {
                best = gap;
                last = it;
                inc = lam;
            }
            if (!n || gap < 0) {
                break;
            }
            double dot = 0;
            for (int k : free) {
                dot += v[k] * (used[2 * k] - used[2 * k + 1]);
            }
            double fac = s2 ? max(0., min(.96, -1.45 * dot / s2)) : 0;
            s2 = 0;
            for (int k : free) {
                double y = v[k] = fac * v[k] + int(used[2 * k]) - int(used[2 * k + 1]);
                s2 += y * y;
            }
            double goal = min(scaled(best) - min(.01, 1. / (it + 10)), target);
            double step = min(.3 * CS, alpha * (gap - goal * CS) / s2);
            for (int k : free) {
                int delta = quant(step * v[k]);
                move(k, delta);
            }
            if (it - last > 30) {
                alpha *= .74;
                lam = inc;
                last = it;
                fill(v.begin(), v.end(), 0.);
                s2 = 0;
            }
        }
        lam = std::move(inc);
    }

    // Fix every variable whose opposite value would exceed the available
    // budget. The price record suffices for a verifier to derive all fixes.
    bool propagate(Int slack) {
        if (slack < 0) {
            proof.emit('C', free, lam);
            return false;
        }
        for (auto &b : d) {
            b.marg(lam, diff, work);
        }
        front.clear();
        int cnt = 0;
        for (int k : free) {
            int h = 2 * k;
            Cost x = diff[h], y = diff[h + 1];
            Cost a = max(0, x) + max(0, y), b = -min(0, x) - min(0, y);
            if (a > slack || b > slack) {
                if (a > slack && b > slack) {
                    proof.emit('P', free, lam);
                    return false;
                }
                fixed[k] = b > slack;
                stack.push_back(k);
                cnt++;
                act[k] = false;
            } else {
                act[k] = max(a, b) <= width * CS || used[h] != used[h + 1];
                if (act[k]) {
                    front.push_back(k);
                }
            }
        }
        if (cnt) {
            proof.emit('P', free, lam);
            fixes += cnt;
            prepare();
        }
        return true;
    }

    // For the next optimization pass, leave less promising prices as they
    // are and fold their decisions into each local table. No choice is lost.
    void fold() {
        core.clear();
        rem = budget;
        for (auto &b : d) {
            NodeData n;
            n.m = b.m;
            n.f = b.f;
            n.arc.reserve(b.arc.size());
            auto u = n.f.data(), v0 = work.data();
            int R = n.m;
            for (auto e : b.arc) {
                if (act[e.h / 2]) {
                    n.arc.push_back(e);
                } else {
                    NodeData::advance(v0, u, R, e.a, lam[e.h]);
                    swap(u, v0);
                }
            }
            if (n.arc.empty()) {
                rem -= u[0];
                continue;
            }
            if (u != n.f.data()) {
                copy(u, u + R, n.f.begin());
            }
            core.push_back(move(n));
        }
    }

    void gather(Prox &p);
    int pick();
    int node();
    void walk(int dep);
    void run();
};

// Send part of each conditional cost difference to the other endpoint.
// During the reverse pass the suffix already includes each price change.
template <bool equal>
void flow(NodeData &b, vector<Cost> &lam, vector<Cost> &last, vector<Cost> &work, double wt) {
    int R = b.m;
    auto y = work.data(), v = y + R;
    auto z = b.data();
    copy(b.f.begin(), b.f.end(), z);
    for (auto e : b.arc) {
        b.advance(z + R, z, R, e.a, lam[e.h]);
        z += R;
    }
    b.val = z[0];
    fill(y, y + R, INT_MAX / 2);
    y[0] = 0;
    for (int j = int(b.arc.size()) - 1; j >= 0; j--) {
        auto e = b.arc[j];
        int a = e.a;
        z -= R;
        Cost no = INT_MAX, yes = INT_MAX;
        for (int r = 0; r < R - a; r++) {
            no = min(no, z[r] + y[r]);
            yes = min(yes, z[r + a] + y[r]);
        }
        for (int r = R - a; r < R; r++) {
            no = min(no, z[r] + y[r]);
            yes = min(yes, z[r + a - R] + y[r]);
        }
        Cost c = lam[e.h];
        yes += c;
        int delta = yes - no;
        int other = last[e.h ^ 1];
        int t = int(wt * delta);
        if (equal && ((delta > 0 && other > 0) || (delta < 0 && other < 0))) {
            int d = (delta - other) / 2;
            t = delta > 0 ? max(0, d) : min(0, d);
        }
        t = t / grid * grid;
        last[e.h] = delta - t;
        last[e.h ^ 1] += t;
        lam[e.h] -= t;
        lam[e.h ^ 1] += t;
        b.advance(v, y, R, R - a, c - t);
        swap(v, y);
    }
}

void push(vector<NodeData> &d, Search &q, double wt, bool eq, bool reverse = false) {
    int l = d.size();
    for (int j = 0; j < l; j++) {
        auto &b = d[reverse ? l - 1 - j : j];
        eq ? flow<true>(b, q.lam, q.diff, q.work, wt) : flow<false>(b, q.lam, q.diff, q.work, wt);
    }
}

void settle(Search &q, int cycles) {
    for (int i = 0; i < cycles; i++) {
        auto g0 = q.solve();
        push(q.d, q, .75, (i % 5 != 4), i % 2);
        auto gap = q.solve();
        assert(gap <= g0);
    }
}

// Pairwise Frank-Wolfe on the convex hull of the currently available columns.
struct Col {
    vector<int> h;
    double f, prob;

    double price(const vector<double> &y) const {
        double v = f;
        for (int x : h) {
            v += y[x];
        }
        return v;
    }
};

struct Hull {
    NodeData &b;
    vector<Col> c;

    Hull(NodeData &b) : b(b) {}

    void add(const vector<char> &used, const vector<Cost> &lambda) {
        Col d;
        d.f = b.val;
        d.prob = c.empty();
        for (auto e : b.arc) {
            if (used[e.h]) {
                d.h.push_back(e.h);
                d.f -= lambda[e.h];
            }
        }
        for (auto &x : c) {
            if (x.h == d.h) {
                return;
            }
        }
        c.push_back(move(d));
    }

    double shift(vector<double> &y, double rho) {
        int l = 0, h = 0;
        double lo = 1e12, hi = -1e12;
        for (int j = 0; j < (int)c.size(); j++) {
            double k = c[j].price(y);
            if (k < lo) {
                lo = k;
                l = j;
            }
            if (c[j].prob > 1.e-10 && k > hi) {
                hi = k;
                h = j;
            }
        }
        if (hi - lo < .2) {
            return 0;
        }
        auto &L = c[l];
        auto &H = c[h];
        int dist = L.h.size() + H.h.size();
        for (auto x : L.h) {
            for (auto z : H.h) {
                dist -= 2 * (x == z);
            }
        }
        double step = min((hi - lo) / (rho * dist), H.prob);
        L.prob += step;
        H.prob -= step;
        double u = step * rho;
        for (auto x : L.h) {
            y[x] += u;
            y[x ^ 1] -= u;
        }
        for (auto x : H.h) {
            y[x] -= u;
            y[x ^ 1] += u;
        }
        return step * (hi - lo);
    }
};

// Stabilize dual prices with a quadratic penalty. Separate adds new
// optimal local assignments, and shift redistributes their probabilities.
// Only validated price bounds, never the probabilities, can prune a node.
struct Prox {
    Search &q;
    vector<double> y;
    vector<Cost> bestL;
    vector<Hull> a;
    Int best;
    vector<NodeData> &d;
    vector<int> &free;
    Int budget;

    Prox(Search &q)
        : q(q), y(q.K * 2), bestL(q.lam), best(INT64_MAX), d(q.core), free(q.front), budget(q.rem) {
        a.reserve(d.size());
        for (auto &b : d) {
            a.emplace_back(b);
        }
    }

    int separate(bool first = false) {
        Int slack = budget;
        int added = 0;
        for (auto &h : a) {
            auto &b = h.b;
            slack -= b.solve(q.lam, q.used);
            int len = h.c.size();
            if (first) {
                h.add(q.used, q.lam);
            } else {
                double lo = 1.e12;
                for (auto &x : h.c) {
                    lo = min(lo, x.price(y));
                }
                if (lo > b.val + .1) {
                    h.add(q.used, q.lam);
                }
            }
            added += len < int(h.c.size());
        }
        if (slack < best) {
            best = slack;
            for (int k : free) {
                bestL[k * 2] = q.lam[k * 2];
            }
        }
        return added;
    }

    void start(double rho) {
        for (int k : free) {
            int h = k * 2;
            y[h] = q.lam[h];
            y[h + 1] = q.lam[h + 1];
        }
        for (auto &hh : a) {
            for (auto &c : hh.c) {
                if (c.prob > 0) {
                    for (int h : c.h) {
                        y[h] += c.prob * rho;
                        y[h ^ 1] -= c.prob * rho;
                    }
                }
            }
        }
    }

    void save() {
        for (int k : free) {
            q.lam[k * 2] = bestL[k * 2];
            q.lam[k * 2 + 1] = q.cost[k] - q.lam[k * 2];
            q.freq[k] = 0;
        }
        for (auto &hh : a) {
            for (auto &c : hh.c) {
                if (c.prob > 0) {
                    for (int h : c.h) {
                        q.freq[h >> 1] += .5 * c.prob;
                    }
                }
            }
        }
    }

    double iterate(double rho, int maxround) {
        double improv = 0;
        for (int j = 0; j < maxround; j++) {
            improv = 0;
            for (auto &h : a) {
                if (h.c.size() > 1) {
                    improv += h.shift(y, rho);
                }
            }
            if (improv < .05) {
                break;
            }
        }
        return improv;
    }

    void run(int stages, int rounds, int inner, double r0) {
        double rho = CS * r0;
        separate(true);
        for (int i = 0; i < stages; i++) {
            start(rho);
            for (int j = 0; j < rounds; j++) {
                double dx = iterate(rho, inner);
                for (int k : free) {
                    q.lam[2 * k] = quant(y[2 * k]);
                    q.lam[2 * k + 1] = q.cost[k] - q.lam[2 * k];
                }
                int n = separate();
                if (best < 0 || (!n && dx < .05)) {
                    break;
                }
            }
            save();
            if (best < 0) {
                return;
            }
            rho = min(.5 * CS, rho * 2.3);
        }
    }
};

// Estimate how strongly fixing an edge will influence nearby decisions.
void Search::gather(Prox &p) {
    for (int k : front) {
        corr[2 * k] = corr[2 * k + 1] = 0;
    }
    for (auto &h : p.a) {
        list.clear();
        int n = 0;
        for (auto &e : h.b.arc) {
            if (freq[e.h / 2] > .01 && freq[e.h / 2] < .99) {
                list.push_back(e.h);
            }
        }
        n = list.size();
        if (!n) {
            continue;
        }
        for (int x : list) {
            double pr = 0;
            for (int z : list) {
                tmp[z] = 0;
            }
            for (auto &a : h.c) {
                if (a.prob > 1.e-5 && find(a.h.begin(), a.h.end(), x) != a.h.end()) {
                    for (int z : a.h) {
                        tmp[z] += a.prob;
                    }
                    pr += a.prob;
                }
            }
            if (pr < .01 || pr > .99) {
                continue;
            }
            double mult = 1. / (pr * (1. - pr)), v = 0;
            for (int z : list) {
                if (z != x) {
                    double t = (tmp[z] - pr * freq[z / 2]) * mult;
                    v += t * t;
                }
            }
            corr[x] = v;
        }
    }
}

int Search::pick() {
    int best = -1;
    double top = -1;
    for (int k : front) {
        double f = clamp(freq[k], .0001, .9999);
        double h = f * (1 - f);
        double x = corr[2 * k], y = corr[2 * k + 1];
        auto &e = w.ed[k];
        double p = w.bl[e.i].m, q = w.bl[e.j].m;
        h = h * h * (1 + x + y) * sqrt(min(p, q));
        if (h > top) {
            top = h;
            best = k;
        }
    }
    return best;
}

// One full round of price redistribution, then a series of inexpensive
// proximal improvements with a smaller set of changing prices.
int Search::node() {
    ++nodes;
    prepare();
    Int gap = solve();
    if (gap < 0) {
        proof.emit('C', free, lam);
        return -1;
    }
    if (free.empty()) {
        return -2;
    }
    for (int r = 0; r < cycles; r++) {
        push(d, *this, .65, true, r % 2);
        gap = solve();
        if (!propagate(gap)) {
            return -1;
        }
        if (free.empty()) {
            return -2;
        }
        if (front.empty()) {
            return free[0];
        }
        fold();
        Prox p(*this);
        p.run(stages, sep, inner, rho);
        rounds++;
        if (p.best < 0) {
            proof.emit('C', free, lam);
            return -1;
        }
        if (r + 1 == cycles || gap - p.best < CS / 1000) {
            gather(p);
            return pick();
        }
    }
    throw logic_error("missing branch");
}

void Search::walk(int dep) {
    if (nodes && nodes % 5000 == 0) {
        printf("visits %lld leaves %lld completed weight %.6g t=%.3f s\n", nodes, leaves, done,
               now());
        fflush(stdout);
    }
    size_t old = stack.size();
    int k = node();
    if (k < 0) {
        if (k == -2) {
            proof.endcase();
            leaves++;
        }
        done += ldexp(1., -dep);
    } else {
        if (fixed[k] != -1) {
            throw logic_error("split of fixed variable");
        }
        proof.branch(k);
        auto keys = free;
        vector<Cost> bak;
        bak.reserve(keys.size());
        for (int i : keys) {
            bak.push_back(lam[2 * i]);
        }
        // Both children inherit the same last recorded prices. Search
        // multipliers may already differ from those recorded in the proof.
        auto parent = proof.last;
        fixed[k] = 1;
        walk(dep + 1);
        proof.last = move(parent);
        for (size_t j = 0; j < keys.size(); j++) {
            int i = keys[j];
            lam[2 * i] = bak[j];
            lam[2 * i + 1] = cost[i] - bak[j];
        }
        fixed[k] = 0;
        walk(dep + 1);
        fixed[k] = -1;
    }
    while (stack.size() > old) {
        fixed[stack.back()] = -1;
        stack.pop_back();
    }
}

void Search::run() {
    initialize(800, 1.7, .95);
    for (int j = 0; j < 12; j++) {
        settle(*this, j ? 1 : 5);
        Int gap = solve();
        if (!propagate(gap)) {
            proof.close();
            return;
        }
        if (free.empty()) {
            proof.endcase();
            proof.close();
            return;
        }
        if (front.empty()) {
            break;
        }
        fold();
        Prox p(*this);
        p.run(5, 12, 12, .035);
        if (p.best < 0) {
            proof.emit('C', free, lam);
            proof.close();
            return;
        }
    }
    printf("cap %d, %d shared terms, %zu still free. Root slack %.8f t=%.3f s\n", w.N, K,
           free.size(), scaled(solve()), now());
    fflush(stdout);
    walk(0);
    proof.close();
    printf("visits %lld leaves %lld fixes %lld price records %lld t=%.3f s\n", nodes, leaves, fixes,
           proof.records, now());
}

int main(int argc, char **argv) {
    try {
        now();
        if (argc != 3) {
            throw invalid_argument("usage: prove 10|11 output.proof");
        }
        int n = parse_target(argv[1]);
        World w(n == 10 ? 22794 : 60592, n, n == 10 ? 29 : 39);
        Search q(w, argv[2]);
        q.run();
    } catch (const exception &e) {
        cerr << e.what() << endl;
        return 1;
    }
}
