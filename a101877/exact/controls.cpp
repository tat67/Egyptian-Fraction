// Exercise the independent checker on feasible instances from witnesses/.
// The production executable always uses the two lower caps.
#define A101877_NO_MAIN
#include "check.cpp"
#include <fstream>
#include <random>

// Compare the code used for propagation with direct enumeration on a
// selection of small local problems. Include signed and asymmetric prices.
void test_marginals(Checker &c, const State &witness) {
    mt19937 rng(c.K);
    for (int i : c.active) {
        const auto &p = c.primes[i];
        State state = witness;
        vector<Term> free;
        int base = 0;
        for (auto e : p.both) {
            if (free.size() < 8 && rng() % 3 != 0) {
                state[e.x] = -1;
                free.push_back(e);
                c.price[e.x] = 512 * (int(rng() % 8193) - 4096);
                c.loss0[e.x] = c.loss1[e.x] = 0;
            } else {
                base += e.a * state[e.x];
            }
        }
        I best = INF;
        Values zero(free.size(), INF), one(free.size(), INF);
        for (unsigned bits = 0; bits < (1u << free.size()); ++bits) {
            int res = base;
            I value = 0;
            for (size_t j = 0; j < free.size(); ++j) {
                if ((bits >> j) & 1) {
                    int k = free[j].x;
                    res += free[j].a;
                    value += i == c.edge[k].first ? c.price[k] : c.edge[k].cost - c.price[k];
                }
            }
            value += p.low[res % p.m] / Q;
            best = min(best, value);
            for (size_t j = 0; j < free.size(); ++j) {
                I &v = ((bits >> j) & 1 ? one : zero)[j];
                v = min(v, value);
            }
        }
        require(c.block(i, state, true) == best, "local minimum differs from enumeration");
        for (size_t j = 0; j < free.size(); ++j) {
            int k = free[j].x;
            require(zero[j] == best + c.loss0[k] && one[j] == best + c.loss1[k],
                    "conditional minimum differs from enumeration");
        }
    }
}

void feasible(int goal, int cap, int cutoff, const string &path) {
    Checker c(goal, cap, cutoff);
    ifstream f(path);
    require(bool(f), "cannot read control witness");
    vector<bool> omit(cap + 1, true);
    int x;
    while (f >> x) {
        omit.at(x) = false;
        if (f.peek() == ',') {
            f.get();
        }
    }
    require(!omit[cap], "unexpected control maximum");
    State known;
    for (auto e : c.edge) {
        known.push_back(omit[e.x]);
    }
    test_marginals(c, known);
    c.keep_tail(known);
    require(c.tails.size() == 1, "discarded feasible assignment");
    const auto &tail = c.tails.front();
    I left = tail.slack;
    for (size_t j = 0; j < c.primes.size(); ++j) {
        const Prime &p = c.primes[j];
        int r = tail.res[j];
        I cost = 0;
        int sum = 0;
        for (auto t : p.alone) {
            if (omit[t.x]) {
                cost += c.weight[t.x];
                sum = (sum + t.a) % p.R;
            }
        }
        require(sum == p.needed(r), "private residue mismatch");
        I delta = cost - p.low[r];
        require(delta >= 0, "underestimated private minimum");
        if (delta > I(p.alone.size())) {
            Values limits(p.m, -1);
            limits[r] = delta;
            vector<Values> add;
            p.excesses(c.weight, limits, add);
            require(binary_search(add[r].begin(), add[r].end(), delta),
                    "missing private alternative");
            left -= delta;
        }
    }
    for (int d : c.small) {
        if (omit[d]) {
            left -= c.weight[d];
        }
    }
    require(left >= 0 && left <= 2 * cap, "missed a feasible residual sum");
    if (goal <= 8) {
        bool rejected = false;
        try {
            c.finish();
        } catch (const runtime_error &e) {
            rejected = string(e.what()) == "unresolved residual sum";
        }
        require(rejected, "accepted a feasible residual case");
    }
    printf(
        "PASS  n=%d, feasible cap %d, %zu local minima and conditional costs, witness residual\n",
        goal, cap, c.active.size());
}

int main(int argc, char **argv) {
    try {
        require(argc == 2, "usage: controls directory-with-witnesses");
        string dir = string(argv[1]) + "/witness_n";
        feasible(7, 1243, 11, dir + "7_max1243.txt");
        feasible(8, 3228, 15, dir + "8_max3228.txt");
        feasible(9, 8498, 21, dir + "9_max8498.txt");
        feasible(10, 22795, 29, dir + "10_max22795.txt");
        feasible(11, 60593, 39, dir + "11_max60593.txt");
    } catch (const exception &e) {
        fprintf(stderr, "FAIL  %s\n", e.what());
        return 1;
    }
}
