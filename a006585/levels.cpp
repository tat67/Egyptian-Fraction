// levels.cpp -- size of the search tree of a006585.cpp, without solving anything.
//
// For N terms it walks all prefixes (x_1..x_d), d <= N-3, with exactly the term ranges used by
// a006585.cpp, and reports
//   * the number of prefixes of each length d <= N-3,
//   * W = sum over the prefixes of length N-3 of the number of admissible x_{N-2}
//         (= the number of "two terms left" nodes the plain enumerator has to solve),
//   * a histogram of that number R per prefix (how much of W sits in long ranges).
// Exact integer arithmetic (128 bit, overflow-checked).  Usage: levels N [threads]
#include <algorithm>
#include <atomic>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
typedef unsigned __int128 u128;
typedef uint64_t u64;

static inline u64 gcd64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
static inline u128 gcd128(u128 a, u128 b) {
    while (b) {
        if ((a >> 64) == 0 && (b >> 64) == 0) return gcd64((u64)a, (u64)b);
        u128 t = a % b; a = b; b = t;
    }
    return a;
}
static int N;
// --sample K LEN SEED: draw K two-terms-left nodes uniformly at random inside every bucket
// 2^i <= R < 2^(i+1) and print, for each, the prefix and a window of LEN consecutive values of
// x_{N-2} starting at the drawn node (clipped to the admissible range of that prefix).
static bool g_sampling = false;
static std::vector<std::vector<u128>> g_targets(130);   // sorted targets per bucket
static u128 g_cum[130];
static size_t g_next[130];
static u64 g_len = 20000;
static u64 g_pre[16];
struct Stat {
    u64 level[16] = {0};
    u128 W = 0;
    u64 hcnt[130] = {0};      // prefixes with 2^i <= R < 2^(i+1)
    u128 hsum[130] = {0};     // sum of R over those
    void add(const Stat& o) {
        for (int i = 0; i < 16; i++) level[i] += o.level[i];
        W += o.W;
        for (int i = 0; i < 130; i++) { hcnt[i] += o.hcnt[i]; hsum[i] += o.hsum[i]; }
    }
};
static std::string s128(u128 v) { std::string s; if (!v) return "0"; while (v) { s.insert(s.begin(), char('0' + (int)(v % 10))); v /= 10; } return s; }
static inline bool range(int k, u128 p, u128 q, u128 m, u128& lo, u128& hi) {
    lo = q / p + 1;
    if (lo <= m) lo = m + 1;
    u128 kq;
    if (__builtin_mul_overflow((u128)k, q, &kq)) { fprintf(stderr, "overflow\n"); exit(2); }
    hi = (kq - 1) / p;
    return hi >= lo;
}
static void walk(Stat& s, int k, u128 p, u128 q, u128 m) {
    u128 lo, hi;
    if (!range(k, p, q, m, lo, hi)) return;
    if (k == 3) {
        u128 R = hi - lo + 1;
        s.W += R;
        int b = 0;
        for (u128 t = R; t > 1; t >>= 1) b++;
        s.hcnt[b]++; s.hsum[b] += R;
        if (g_sampling) {
            while (g_next[b] < g_targets[b].size() && g_targets[b][g_next[b]] < g_cum[b] + R) {
                // The target picks this prefix with probability proportional to R.  The window
                // is the whole range if R <= LEN; otherwise its start is uniform in
                // [lo-(LEN-1), hi] and the window is clipped to [lo, hi], so that every node of
                // the prefix is covered with the same probability.
                u128 x = lo, xe = hi;
                if (R > g_len) {
                    u128 t = g_targets[b][g_next[b]];
                    u64 z = (u64)t ^ (u64)(t >> 64) ^ 0x5851f42d4c957f2dull;
                    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull; z = (z ^ (z >> 27)) * 0x94d049bb133111ebull; z ^= z >> 31;
                    u128 u = (u128)z % (R + g_len - 1);
                    xe = lo + u;
                    if (xe > hi) xe = hi;
                    x = u >= g_len - 1 ? lo + u - (g_len - 1) : lo;
                }
                printf("S %d", b);
                for (int i = 0; i < N - 3; i++) printf("%c%" PRIu64, i ? ',' : ' ', g_pre[i]);
                printf(" %s %s %s %s\n", s128(x).c_str(), s128(xe).c_str(), s128(p).c_str(), s128(q).c_str());
                g_next[b]++;
            }
            g_cum[b] += R;
        }
        return;
    }
    for (u128 x = lo; x <= hi; x++) {
        u128 D = p * x - q, den;
        if (__builtin_mul_overflow(q, x, &den)) { fprintf(stderr, "overflow\n"); exit(2); }
        u128 g = gcd128(D, den);
        s.level[N - k + 1]++;
        g_pre[N - k] = (u64)x;
        walk(s, k - 1, D / g, den / g, x);
    }
}
int main(int argc, char** argv) {
    N = atoi(argv[1]);
    int T = argc > 2 ? atoi(argv[2]) : (int)std::thread::hardware_concurrency();
    int K = 0;
    u64 seed = 1;
    if (argc > 2 && std::string(argv[2]) == "--sample") {
        if (argc < 6) { fprintf(stderr, "levels N --sample K LEN SEED\n"); return 1; }
        K = atoi(argv[3]); g_len = strtoull(argv[4], 0, 10); seed = strtoull(argv[5], 0, 10);
        T = 1;
    }
    if (N < 4) { fprintf(stderr, "N >= 4\n"); return 1; }
    // jobs: prefixes of length min(3, N-3)
    struct J { u128 p, q, m; int k; };
    std::vector<J> jobs;
    Stat tot;
    int depth = std::min(3, N - 3);
    std::vector<J> cur = {{1, 1, 0, N}};
    for (int d = 0; d < depth; d++) {
        std::vector<J> nxt;
        for (auto& j : cur) {
            u128 lo, hi;
            if (!range(j.k, j.p, j.q, j.m, lo, hi)) continue;
            for (u128 x = lo; x <= hi; x++) {
                u128 D = j.p * x - j.q, den = j.q * x, g = gcd128(D, den);
                tot.level[d + 1]++;
                nxt.push_back({D / g, den / g, x, j.k - 1});
            }
        }
        cur.swap(nxt);
    }
    jobs = cur;
    std::atomic<size_t> next(0);
    std::mutex mu;
    std::vector<std::thread> th;
    for (int t = 0; t < T; t++) th.emplace_back([&]() {
        Stat s;
        for (;;) {
            size_t i = next.fetch_add(1);
            if (i >= jobs.size()) break;
            walk(s, jobs[i].k, jobs[i].p, jobs[i].q, jobs[i].m);
        }
        std::lock_guard<std::mutex> lk(mu);
        tot.add(s);
    });
    for (auto& t : th) t.join();
    if (K > 0) {
        // second, single-threaded pass in a fixed order: locate the drawn nodes
        auto rnd = [&]() { seed += 0x9e3779b97f4a7c15ull; u64 z = seed; z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull; z = (z ^ (z >> 27)) * 0x94d049bb133111ebull; return z ^ (z >> 31); };
        for (int b = 0; b < 130; b++) if (tot.hcnt[b]) {
            for (int k = 0; k < K; k++) { u128 r = ((u128)rnd() << 64) | rnd(); g_targets[b].push_back(r % tot.hsum[b]); }
            std::sort(g_targets[b].begin(), g_targets[b].end());
        }
        g_sampling = true;
        Stat s2;
        walk(s2, N, 1, 1, 0);
        if (s2.W != tot.W) { fprintf(stderr, "sampling pass disagrees with the counting pass\n"); return 2; }
    }
    printf("N=%d\nprefixes by length:", N);
    for (int d = 1; d <= N - 3; d++) printf(" %d:%" PRIu64, d, tot.level[d]);
    printf("\nW (two-terms-left nodes of the plain enumerator) = %s\n", s128(tot.W).c_str());
    printf("%-8s %14s %24s %8s\n", "R>=2^i", "prefixes", "sum of R", "cum.%");
    long double cum = 0, W = (long double)tot.W;
    for (int i = 0; i < 130; i++) if (tot.hcnt[i]) {
        cum += (long double)tot.hsum[i];
        printf("%-8d %14" PRIu64 " %24s %8.4f\n", i, tot.hcnt[i], s128(tot.hsum[i]).c_str(), (double)(100 * cum / W));
    }
    return 0;
}
