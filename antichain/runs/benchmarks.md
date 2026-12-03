# Benchmarks: old method vs. the new engine (`padic_search.cpp`)

Machine: 4 cores (this container). All times wall-clock; "thread-s" = wall time x threads.

## Case (a): K = 42, shape 41 + 1 (41 elements <= 1140, one element > 1140)

| version | method | measured | result / ETA |
|---|---|---|---|
| old (`complete_search.cpp` family) | enumerate every main set in the value window, test each (cover test, inner clique rule) | value window holds ~2*10^12 semiprime main sets (README); measured throughput of the same enumerator on 40+2: 987,428,295 leaves in 1,255 s on 3 threads = 2.6*10^5 leaves/thread-s | ETA ~ 7.6*10^6 thread-s = **~22 days on 4 cores** for the semiprime sets alone (README: "days"); the sets with non-semiprime elements were not even enumerable (> 10^6 sets X) |
| new v1 | prime-by-prime DFS, exact states, U-mode, value bounds only | 3.7-5*10^6 nodes/thread-s; blocks >= 73 alone: 4.0*10^8 configurations | no ETA (tree far too large below the large primes) |
| new v2 | + candidate lists by meet in the middle (one list per configuration of the large primes) | ~90 materialisations/s; 2.05*10^7 configurations of the blocks >= 113 | ETA > 60 h for that zone alone |
| new v3 | + "middle primes first" order, sorted candidate lists, residue-aware loss bound, one-sided enumeration | 2,333 materialisations in 75 s (1 thread), all lists empty, up to 1.2*10^6 parts per list | no ETA (not finished in several minutes; lists overflow for cheap configurations) |
| new v4 | + balanced meet in the middle, adaptive tasks; still "middle primes first" (`--first 17 70`) | 24,597 materialisations in 90 s (4 threads), then stalls on overflowing lists | no ETA (hours at least) |
| **new v5 (final)** | same code, natural order of the primes (large primes first) | **complete: 230,116 nodes, 211,896 materialisations, 2,010 candidates, 0 solutions, 264 s on 4 threads (1,055 thread-s)** | done |

Speed-up of the final engine over the old method on case (a): about **7,000x** in thread-seconds
(7.6*10^6 / 1.06*10^3), and it covers the non-semiprime main sets as well, which the old method did not.

## Case (b): K = 42, shape 42 + 0 with at least one non-semiprime element

| version | method | measured | result |
|---|---|---|---|
| old | one exhaustive run per admissible set X of non-semiprime elements | `xsets.py 42 0` did not finish: > 1.1*10^6 sets X | not attempted |
| **new (final)** | one run over the full universe (all 924 integers <= 1140 with >= 2 prime factors; X is not enumerated at all) | root cut by the loss bound: 1 node, 0.5 s. Without the loss bound: 17,985 nodes, 0.5 s. Without loss bound and root pruning: 68,772 nodes, 0.1 s | done, no solution |

## Sanity/gate runs used as benchmarks (final engine)

| run | size | time |
|---|---|---|
| `./padic_search 1140 48 0 --semi` (48 semiprimes <= 1140, 28 solutions) | 1,807,090 nodes | 0.24 s |
| `./padic_search 1140 48 1 --semi --nprimes 2` (47 + 1, 72 solutions) | 8,144,960 nodes, 129 materialisations | 0.83 s (4 threads) |
| lower-bound shapes K = 38..41, J <= 1 | see `runs/k*_J*.log` | 0.4 s .. 48 s |

Later benchmark entries (K = 43) are appended below.
