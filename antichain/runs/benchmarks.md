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

## K = 43, shape 42 + 1 (42 elements <= 1140, one element > 1140)

Fixed samples: (i) the first 520 s of the search on 4 threads; (ii) the complete K = 42 instance of the same shape (41 + 1).

| version | method | sample (i): first 520 s, 4 threads | sample (ii): K = 42, 41+1, complete | K = 43 result / ETA |
|---|---|---|---|---|
| old (`complete_search` family) | every main set in the value window | - | ~2*10^12 main sets, ETA ~22 days (see above) | not attempted (window several times larger) |
| engine, M-first (v5 above; U-mode + candidate lists) | 2.4/2.5 | 9 ppm of the tree: 1,053 tasks done, 3,220 pending, 4,625 nodes, 2,168 materialisations of ~1.5*10^6 parts each, no candidate (`k43_J1_umode.log`) | 264 s (230,116 nodes) | ETA ~ 520 s / 9*10^-6 = **~670 days** |
| root list v1 (`--rootlist`, residues by modular arithmetic, budget `bmax` at every node) | 2.10 | first 150 s: 18 of 4,561 tasks; ~1.1*10^7 enumeration nodes/thread-s; extrapolated from the node count 6.5*10^11 (bound `bmax`): ~4 h for the list | 273.5 s (1.205*10^10 nodes, 1,190 candidates) | ETA ~4-6 h |
| **root list v2 (final)**: discrete-log residues (no division in the inner loops), per-node limit `lim`, third prime tested inline | 2.10 | 404 tasks, 6.3*10^10 nodes (3.0*10^7 nodes/thread-s) | **87.3 s** (7.28*10^9 nodes, 1,190 candidates, 0 solutions) | **complete: 5,427 s** (root list 5,405 s: 4.16*10^11 nodes, 286,844 candidates; search 22 s: 1,742,124 nodes); 0 solutions |

Speed-up on K = 43, 42+1: M-first -> root list v2 about **10^4x** (670 days -> 1.5 h); root list v1 -> v2 about 3.1x
(measured on sample (ii): 273.5 s -> 87.3 s, identical candidate list and result).
On K = 42, 41+1 the final engine now has two independent complete runs: M-first 264 s, root list 87 s (old method: ~22 days).

## K = 43, shape 43 + 0

| version | measured | result |
|---|---|---|
| old | no method (the non-semiprime sets X cannot be enumerated) | - |
| engine | 1,612 nodes, 0.5 s; `--noloss`: 86,988 nodes, 0.5 s | no solution |

## Constructive search (`plain_search`): fixer solver on heavy cores (NOTES 9.2)

Fixed sample: the 8 cores of `./plain_search 83 43 4 3000` on which the standard solver hit its work cap
(`runs/ps83_J4_w3000.capped`; denominators with 18..21 primes, 44,908..180,039 admissible fixers).

| solver | measured (4 threads) | result |
|---|---|---|
| standard (bounded recursion, binary search for the last term), cap 2*10^9 | 219 s for the 8 cores, all capped (~1.8*10^7 steps/thread-s) | not exhausted |
| standard, cap 10^11 | 540 s, none of the 8 cores finished | not exhausted |
| **meet in the middle** (`MITM=4`, top terms hashed, bottom pairs joined modulo 1009) | **106 s for all 8 cores** (1.9..8.1 million top parts, 0.6..10.3 billion pairs per core) | exhausted, no solution |

Speed-up on this sample: more than 40x (lower bound; the standard solver never finished). Whole families:

| run | cores | wall time (4 threads) | solver |
|---|---|---|---|
| `F(83, 3000, 4)` | 403,718 | 11,030 s (+ 106 s for the 8 capped cores) | standard, then MITM for the capped cores |
| `F(97, 3000, 4)`, cores with a prime > 83 | 95,082 | 3,884 s (+ 21 s for 3 capped cores) | standard, then MITM |
| `F(101, 3000, 4)`, cores with a prime > 97 | 34,381 | 2,109 s | `HYBRID=2*10^7` (700 cores by MITM), no capped core |
| `F(61, 285, 4)` | 2,744,312 | 634 s | standard |
| `F(97, 228, 5)` | 33,139 | 214 s (+ 1 s for 1 capped core) | standard, then MITM |
