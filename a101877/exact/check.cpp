// Independent integer-only verifier for A101877. C++17, no external libraries.
// Reads an uncompressed certificate from stdin. All decisions are recomputed.
// The solver and its floating point heuristics are not used by this program.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using I = int64_t;
using Values = vector<I>;
constexpr I C = I(1) << 40, Q = I(1) << 20, INF = I(1) << 59;

void require(bool ok, const char *why) {
    if (!ok) {
        throw runtime_error(why);
    }
}

unsigned read_uint() {
    unsigned ans = 0;
    for (int k = 0; k <= 28; k += 7) {
        int b = getchar();
        require(b != EOF && (k < 28 || b <= 15), "invalid integer in proof");
        ans |= unsigned(b & 127) << k;
        if (b < 128) {
            return ans;
        }
    }
    throw runtime_error("bad varint");
}

int inverse(int a, int m) {
    int u = 1, v = 0, n = m;
    while (n) {
        int t = a / n;
        a -= t * n;
        swap(a, n);
        u -= t * v;
        swap(u, v);
    }
    require(a == 1, "no modular inverse");
    return (u % m + m) % m;
}

struct Term {
    int x, a;
}; // denominator or edge number, coefficient

struct Prime {
    int R, target = 0, stride, m;
    vector<Term> alone, both;
    Values low;

    // Ordinary 0/1 subset-sum DP, retaining *all* R residues.
    // The main solver uses a different, digit-by-digit DP.
    void step(const I *src, I *dst, int a, I cost) const {
        for (int i = 0; i < a; i++) {
            dst[i] = min(src[i], src[i + R - a] + cost);
        }
        for (int i = a; i < R; i++) {
            dst[i] = min(src[i], src[i - a] + cost);
        }
    }

    int needed(int r) const { return (target + R - stride * r) % R; }

    void init(const Values &weight) {
        stride = R;
        for (auto t : both) {
            stride = gcd(stride, t.a);
        }
        m = R / stride;
        for (auto &t : both) {
            t.a /= stride;
        }
        Values a(R, INF), b(R);
        a[0] = 0;
        for (auto t : alone) {
            step(a.data(), b.data(), t.a, weight[t.x]);
            a.swap(b);
        }
        low.resize(m);
        for (int r = 0; r < m; r++) {
            low[r] = a[needed(r)];
            require(low[r] < INF, "unreachable local residue");
        }
    }

    // Enumerate every local excess no greater than cap for the requested residues.
    // No double counting is needed. Different choices of equal cost merge.
    void excesses(const Values &weight, const Values &cap, vector<Values> &out) const {
        Values rows(size_t(R) * (1 + alone.size()));
        fill_n(rows.begin(), R, INF);
        rows[0] = 0;
        I *z = rows.data();
        for (auto t : alone) {
            step(z, z + R, t.a, weight[t.x]);
            z += R;
        }
        out.resize(m);
        for (int r = 0; r < m; r++) {
            if (cap[r] >= 0) {
                int s = needed(r);
                I opt = low[r], lim = cap[r] + opt;
                require(z[s] == opt, "local cost mismatch");
                auto visit = [&](auto &&self, int j, int a, I spent) -> void {
                    while (j > 0) {
                        --j;
                        auto t = alone[j];
                        auto prev = rows.data() + size_t(j) * R;
                        int b = (a + R - t.a) % R;
                        bool skip = prev[a] <= lim - spent;
                        bool use = prev[b] <= lim - spent - weight[t.x];
                        if (skip && use) {
                            self(self, j, b, spent + weight[t.x]);
                        } else if (use) {
                            a = b;
                            spent += weight[t.x];
                        } else {
                            require(skip, "unreachable prefix");
                        }
                    }
                    require(a == 0 && spent >= opt && spent <= lim, "bad local enumeration");
                    // Treat tiny increases as zero. Across disjoint private sets this
                    // loses at most K units, covered by the 2*K test in finish().
                    if (spent - opt > I(alone.size())) {
                        out[r].push_back(spent - opt);
                    }
                };
                visit(visit, int(alone.size()), s, 0);
                auto &v = out[r];
                sort(v.begin(), v.end());
                v.erase(unique(v.begin(), v.end()), v.end());
            }
        }
    }
};

struct Edge {
    int x, first;
    I cost;
};

using State = vector<signed char>;

struct FinalCase {
    I slack;
    vector<int> res;
    vector<Values> group;
};

struct Checker {
    int K, n, B;
    Values weight, price, loss0, loss1, rows, suffix, scratch;
    vector<Prime> primes;
    vector<Edge> edge;
    vector<int> small, active;
    vector<FinalCase> tails;
    I ceiling, budget;
    long long rounds = 0, splits = 0, cuts = 0, leaves = 0, fixes = 0, sums = 0;

    Checker(int goal, int cap, int cutoff) : K(cap), n(goal), B(cutoff), weight(K + 1) {
        require(1 <= K && K <= 61000 && 1 <= n && n <= 11 && 1 <= B && B <= 41, "bad parameters");
        require(1LL * (B + 1) * (B + 1) * (B + 1) > K, "cutoff is too small");
        // For E = omitted denominators, sum weight(E) is in
        // [ceiling-K, ceiling] whenever the retained sum is n.
        ceiling = K - C * K * n;
        for (int x = 1; x <= K; x++) {
            weight[x] = C * K / x;
            ceiling += weight[x];
        }
        vector<int> owner(K + 1, -1), second(K + 1, -1), id(K + 1, -1);
        vector<bool> composite(K + 1);
        vector<pair<int, int>> powers;
        for (int p = 2; p <= K; p++) {
            if (!composite[p]) {
                for (int j = 2 * p; j <= K; j += p) {
                    composite[j] = true;
                }
                int u = p;
                while (u <= B) {
                    u *= p;
                }
                if (u > K) {
                    continue;
                }
                // A prime p > 7129 with K/p <= 9 forces all its multiples out.
                // 2520*(1+1/2+...+1/9)=7129. A nonempty subset cannot be 0 mod p.
                if (p > 7129 && K / p <= 9) {
                    for (int x = p; x <= K; x += p) {
                        require(owner[x] < 0, "overlap in forced terms");
                        ceiling -= weight[x];
                        owner[x] = -2;
                    }
                    continue;
                }
                int i = int(powers.size());
                powers.emplace_back(p, u);
                for (int x = u; x <= K; x += u) {
                    require(owner[x] != -2 && second[x] < 0, "more than two large factors");
                    if (owner[x] < 0) {
                        owner[x] = i;
                    } else {
                        second[x] = i;
                    }
                }
            }
        }
        for (int x = 1; x <= K; x++) {
            if (owner[x] == -1) {
                small.push_back(x);
            }
            if (second[x] >= 0) {
                id[x] = int(edge.size());
                edge.push_back({x, owner[x], weight[x] / Q});
            }
        }
        I isolated = 0;
        // For x = p^v d, multiplication by top=p^E makes the term
        // (top / p^v) * inverse(d) modulo R. Lower powers vanish.
        for (auto [p, u] : powers) {
            int i = int(primes.size());
            primes.emplace_back();
            Prime &b = primes.back();
            int top = u;
            while (top <= K / p) {
                top *= p;
            }
            b.R = top / (u / p);
            for (int x = u; x <= K; x += u) {
                int d = x;
                while (d % p == 0) {
                    d /= p;
                }
                int a = int(I(top / (x / d)) * inverse(d % b.R, b.R) % b.R);
                b.target = (b.target + a) % b.R;
                if (id[x] < 0) {
                    b.alone.push_back({x, a});
                } else {
                    b.both.push_back({id[x], a});
                }
            }
            b.init(weight);
            if (b.both.empty()) {
                isolated += b.low[0];
            } else {
                active.push_back(i);
            }
        }
        require(ceiling >= isolated, "negative residual budget");
        // Floor each remaining individual charge and the total budget.
        // Any feasible integer sum still lies within the coarser budget.
        budget = (ceiling - isolated) / Q;
        price.resize(edge.size());
        loss0.resize(edge.size());
        loss1.resize(edge.size());
        suffix.resize(K + 1);
        scratch.resize(K + 1);
    }

    // AE2 stores a signed delta for each still free edge. Charges at the
    // first endpoint are multiples of 512. Their sum with the other
    // endpoint's charge is the coarse cost, independent of the prices.
    void read_prices(const State &state) {
        for (size_t k = 0; k < edge.size(); ++k) {
            if (state[k] < 0) {
                I d = read_uint();
                price[k] += 512 * (d % 2 ? -1 - d / 2 : d / 2);
                require(abs(price[k]) <= (1LL << 31), "invalid price");
            }
        }
    }

    // Minimum charge in one prime. A prefix row at z is the cheapest local
    // completion with residue z supplied by the unprocessed shared decisions.
    // The suffix table below gives the minimum for each possible supplied z.
    I block(int i, const State &state, bool losses) {
        const auto &b = primes[i];
        int m = b.m, r = 0, l = 0;
        for (auto t : b.both) {
            if (state[t.x] > 0) {
                r += t.a;
            }
            if (state[t.x] < 0) {
                ++l;
            }
        }
        r %= m;
        if (!l) {
            return b.low[r] / Q;
        }
        if (rows.size() < size_t(l + 1) * m) {
            rows.resize(size_t(l + 1) * m);
        }
        auto a = rows.data();
        for (int z = 0; z < m; z++) {
            a[z] = b.low[(r + z) % m] / Q;
        }
        // Either endpoint may have a negative charge. A consistent omission
        // always pays the original coarse weight exactly once.
        auto charge = [&](int k) {
            return i == edge[k].first ? price[k] : edge[k].cost - price[k];
        };
        for (auto t : b.both) {
            if (state[t.x] < 0) {
                I c = charge(t.x);
                int h = m - t.a;
                auto dst = a + m;
                for (int z = 0; z < h; z++) {
                    dst[z] = min(a[z], a[z + t.a] + c);
                }
                for (int z = h; z < m; z++) {
                    dst[z] = min(a[z], a[z - h] + c);
                }
                a = dst;
            }
        }
        I opt = a[0];
        if (!losses) {
            return opt;
        }
        fill_n(suffix.begin(), m, INF);
        suffix[0] = 0;
        for (auto it = b.both.rbegin(); it != b.both.rend(); it++) {
            int k = it->x;
            if (state[k] >= 0) {
                continue;
            }
            int h = it->a;
            I c = charge(k);
            a -= m;
            I keep = INF, omit = INF;
            for (int z = 0; z < h; z++) {
                I x = suffix[z], y = suffix[z + m - h] + c;
                keep = min(keep, a[z] + x);
                omit = min(omit, a[z] + y);
                scratch[z] = min(x, y);
            }
            for (int z = h; z < m; z++) {
                I x = suffix[z], y = suffix[z - h] + c;
                keep = min(keep, a[z] + x);
                omit = min(omit, a[z] + y);
                scratch[z] = min(x, y);
            }
            require(min(keep, omit) == opt, "conditional cost mismatch");
            loss0[k] += keep - opt;
            loss1[k] += omit - opt;
            suffix.swap(scratch);
        }
        return opt;
    }

    // Return to the original weight scale once all shared bits are fixed.
    void keep_tail(const State &state) {
        ++leaves;
        I d = ceiling;
        for (int k = 0; k < int(edge.size()); k++) {
            require(state[k] >= 0, "unassigned shared denominator at end");
            if (state[k]) {
                d -= weight[edge[k].x];
            }
        }
        vector<int> res;
        for (const auto &b : primes) {
            int r = 0;
            for (auto t : b.both) {
                if (state[t.x]) {
                    r += t.a;
                }
            }
            r %= b.m;
            d -= b.low[r];
            res.push_back(r);
        }
        if (d >= 0) {
            tails.push_back({d, move(res), {}});
        }
    }

    // Prices and decisions are local to this subtree.
    void visit(State state, int depth) {
        require(depth <= int(edge.size()), "branch depth");
        for (;;) {
            int tag = getchar();
            if (tag == 'E') {
                keep_tail(state);
                return;
            }
            if (tag == 'B') {
                // The two children partition the current feasible set.
                unsigned k = read_uint();
                require(k < edge.size() && state[k] < 0, "invalid split");
                ++splits;
                auto parent = price;
                state[k] = 1;
                visit(state, depth + 1);
                price = move(parent);
                state[k] = 0;
                visit(move(state), depth + 1);
                return;
            }
            require(tag == 'P' || tag == 'C', "expected a price record, branch, or end");
            ++rounds;
            read_prices(state);
            fill(loss0.begin(), loss0.end(), 0);
            fill(loss1.begin(), loss1.end(), 0);
            I slack = budget;
            for (int k = 0; k < int(edge.size()); k++) {
                if (state[k] > 0) {
                    slack -= edge[k].cost;
                }
            }
            for (int i : active) {
                slack -= block(i, state, tag == 'P');
            }
            if (tag == 'C') {
                require(slack < 0, "insufficient bound");
                ++cuts;
                return;
            }
            require(slack >= 0, "wrong propagation record");
            // Slice costs for the two endpoints add because the relaxation
            // minimizes the two blocks independently. Fix all strict violations.
            int count = 0;
            for (int k = 0; k < int(edge.size()); k++) {
                if (state[k] < 0) {
                    if (loss0[k] > slack && loss1[k] > slack) {
                        ++cuts;
                        return;
                    }
                    if (loss0[k] > slack || loss1[k] > slack) {
                        state[k] = loss0[k] > slack;
                        ++count;
                    }
                }
            }
            require(count > 0, "empty propagation");
            fixes += count;
        }
    }

    void finish() {
        if (tails.empty()) {
            return;
        }
        // One pass per prime suffices for every residual case in the tree.
        for (size_t j = 0; j < primes.size(); ++j) {
            const auto &b = primes[j];
            Values cap(b.m, -1);
            for (auto &t : tails) {
                int r = t.res[j];
                cap[r] = max(cap[r], t.slack);
            }
            vector<Values> add;
            b.excesses(weight, cap, add);
            for (auto &t : tails) {
                auto &v = add[t.res[j]];
                if (!v.empty() && v[0] <= t.slack) {
                    t.group.push_back(v);
                }
            }
        }
        for (auto &t : tails) {
            for (int x : small) {
                if (weight[x] <= t.slack) {
                    t.group.push_back({weight[x]});
                }
            }
            sort(t.group.begin(), t.group.end(),
                 [](const Values &a, const Values &b) { return a[0] < b[0]; });
            // At most one excess per prime, or zero. A solution would leave
            // <= K units for reciprocal rounding and <= K discarded above.
            auto scan = [&](auto &&self, size_t start, I left) -> void {
                ++sums;
                require(left > 2 * K, "unresolved residual sum");
                for (size_t j = start; j < t.group.size() && t.group[j][0] <= left; j++) {
                    for (I v : t.group[j]) {
                        if (v > left) {
                            break;
                        }
                        self(self, j + 1, left - v);
                    }
                }
            };
            scan(scan, 0, t.slack);
        }
    }

    void run() {
        require(getchar() == 'A' && getchar() == 'E' && getchar() == '2' &&
                    read_uint() == unsigned(K),
                "wrong proof file");
        visit(State(edge.size(), -1), 0);
        require(getchar() == EOF && !ferror(stdin) && cuts + leaves == splits + 1,
                "unterminated or extra data");
        finish();
        printf("PASS  a(%d) > %d   splits=%lld bounds=%lld fixed=%lld cuts=%lld leaves=%lld "
               "residuals=%zu sums=%lld\n",
               n, K, splits, rounds, fixes, cuts, leaves, tails.size(), sums);
    }
};

#ifndef A101877_NO_MAIN
int main(int argc, char **argv) {
    try {
        auto t = chrono::steady_clock::now();
        require(argc == 2, "usage: check 10|11 < uncompressed-proof");
        string target(argv[1]);
        require(target == "10" || target == "11", "target must be 10 or 11");
        if (target == "10") {
            Checker(10, 22794, 29).run();
        } else {
            Checker(11, 60592, 39).run();
        }
        printf("check time %.3f s\n",
               chrono::duration<double>(chrono::steady_clock::now() - t).count());
    } catch (const exception &e) {
        fprintf(stderr, "FAIL  %s\n", e.what());
        return 1;
    }
}
#endif
