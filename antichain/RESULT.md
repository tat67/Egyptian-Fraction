# RESULT — antichain Egyptian fractions `1 = Σ_{n∈T} 1/n`, no element of `T` dividing another

(`T` finite, elements `≥ 2`; `T = {1}` excluded.) Details, proofs and design notes: [`NOTES.md`](NOTES.md).
Benchmarks: [`runs/benchmarks.md`](runs/benchmarks.md). Logs and checkpoints: [`runs/`](runs/).

## 1. Answer

| | |
|---|---|
| **Minimum size** | **43** (proved: no solution with at most 42 elements; explicit 43-element solutions) |
| Lower bound 42 of the problem statement | **not assumed**: re-proved (no solution with `K ≤ 41`, §3) |
| 43-element solutions known | **42,148** (at least this many exist), all in [`solutions_min.txt`](solutions_min.txt), each verified by three exact programs; 17 from `plain_search`, 40,046 from an external list (11 in both), 2,096 new from `more_search.py` / `reseed.py` (§5) |
| **Exact number of 43-element solutions** | **not determined** — see §5. Proved: every 43-element solution has exactly 2, 3, 4 or 5 elements `> 1140`; there is none with at most one, and none with six or more. |

One minimal solution:

    T43 = { 6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 46, 51, 55, 57, 58, 62, 65, 69, 74, 77, 82, 85, 86,
            87, 91, 93, 95, 106, 111, 115, 118, 122, 129, 133, 155, 159, 183,
            578495, 869159, 47071321, 180891067 }

## 2. Proof structure

Fix `L = 1140`. For a solution `T` with `K` elements let `J` be the number of elements `> L` ("large") and `M` the set
of the `k = K − J` elements `≤ L` ("main set"). Lemmas (proofs in NOTES §1, §2):

* **L1** no element is a prime power (so the universe of main elements is `E = {t ≤ 1140 : ω(t) ≥ 2}`, 924 integers);
* **L2/L3** the sum is an integer iff for every prime `q` the `q`-adic polar parts cancel ("state" `s_q = 0`);
* **value bound** `ub_m` = an upper bound for the reciprocal sum of any `m`-element antichain in `E` (NOTES 2.6);
  a shape `(K, J)` needs `ub_{K−J} + J/1141 ≥ 1`;
* **J = 1**: the large element is determined by `M`: `n = ∏_{s_q ≠ 0} q^{E_q − v_q(s_q)}` with one congruence per prime (NOTES 2.3);
* **loss bound** (NOTES 2.7): a Lagrangian bound that charges every required residue `R_q` at a prime `q ≥ 11` its
  minimal cost `L_q[R_q]`.

| `K` | shape `J` | how it is excluded | run / log |
|---|---|---|---|
| ≤ 37 | all | value bound: `max_m (ub_m + (K−m)/1141) < 1` | `runs/ubtable.log` |
| 38 | ≥ 1 | value bound | `runs/ubtable.log` |
| 38 | 0 | exhaustive search (engine) | `runs/k38_J0.log` |
| 39 | ≥ 2 | value bound | |
| 39 | 0, 1 | exhaustive search (engine) | `runs/k39_J0.log`, `k39_J1.log` |
| 40 | ≥ 3 | value bound | |
| 40 | 0, 1 | exhaustive search (engine) | `runs/k40_J0.log`, `k40_J1.log` |
| 40 | 2 | `complete_search` (171 main sets; no admissible non-semiprime set `X`) | `runs/run40_J2_L1140.txt`, `xsets_40_2.txt` |
| 41 | ≥ 4 | value bound | |
| 41 | 0, 1 | exhaustive search (engine; `J = 1`: 13,896 nodes, 48 s) | `runs/k41_J0.log`, `k41_J1.log` |
| 41 | 2, 3 | `complete_search` (961,585 + 330,660 and 2,007 + 1 main sets) | `runs/run41_*.txt`, `xsets_41_*.txt` |
| 42 | ≥ 5 | value bound | |
| 42 | 4, 3, 2 | `complete_search`: 10,611 + 40; 23,315,868 + 2,777,425; 987,428,295 + 1,069,645,282 main sets, all completions searched, nothing unresolved | `runs/run42_J4_*.txt`, `run42_J3_*.txt`, `run42_J2_*.txt` |
| 42 | **1** (case (a)) | **exhaustive search (engine), two independent complete runs**: M-first 230,116 nodes, 264 s; root-list mode 1,190 candidates, 14,415 nodes, 87 s | `runs/k42_J1.log`, `runs/k42_J1_rootlist.log` |
| 42 | **0** (case (b)) | **exhaustive search (engine)** over the full universe (non-semiprime elements included): cut at the root by the loss bound; without loss bound 17,985 nodes; without loss bound and root pruning 68,772 nodes | `runs/k42_J0*.log` |
| 43 | ≥ 6 | value bound (`ub_37 + 6/1141 < 1`) | `runs/ubtable.log` |
| 43 | 0 | exhaustive search (engine): 1,612 nodes; `--noloss`: 86,988 nodes | `runs/k43_J0*.log` |
| 43 | 1 | exhaustive search (engine, root-list mode): 286,844 candidates `n`, 1,742,124 nodes, 0 solutions | `runs/k43_J1_rootlist.log` |
| 43 | 2, 3, 4, 5 | **open as far as completeness is concerned**; 42,148 solutions known: 2 with `J = 2`, 202 with `J = 3`, 41,529 with `J = 4`, 415 with `J = 5` | `solutions_min.txt` |

Hence no solution has `K ≤ 42` elements, and 43 is attained: **the minimum is 43.**

Re-audit of the earlier claims (NOTES §1, §2.6, §4, §6):

* *L = 1140* is just the split point of the case analysis; nothing depends on it except the shapes.
* *"Value bound for ≥ 5 large elements"* (K = 42): re-derived with the fiber/knapsack bound `ub_m` of the engine
  (`VALUE BOUND: impossible` for `K = 42, J ≥ 5`).
* *Prime-power exclusion*: L1, proved in NOTES §1.
* *Semiprime theorem* (no semiprime set with ≤ 46 elements has an integral reciprocal sum): **no longer used**;
  the cases it covered (42 + 0 with semiprimes only) are inside the engine run for 42 + 0.
* *Lower bound 42*: no longer assumed (table above, `K ≤ 41`).

## 3. Algorithms and why they are exact

All programs use integer arithmetic only (64/128/256-bit integers; no `float`, `double` or `long double` anywhere).
Bounds are kept in fixed point with unit `2^-60` and rounded in the safe direction; equalities are decided by exact
congruences (states modulo `q^{E_q}`) plus a window argument (NOTES 2.3).

* **`padic_search.cpp`** (new engine, `J ∈ {0, 1}`): depth-first search over the elements of `M` grouped by their
  largest prime, large primes first; when all elements divisible by a prime `q` are decided, the state `s_q` is final.
  `J = 0`: a final non-zero state cuts. `J = 1`: either *M-first* (the set `U` of primes with non-zero state grows; all
  admissible `n` are listed by meet in the middle as soon as the list is short, then filtered prime by prime), or
  *root list* (`--rootlist`): all integers `n` that pass the loss test at the root are enumerated first (pivot meet in
  the middle over the prime set of `n`; NOTES 2.10), then the search runs in list mode from the first node.
  Pruning rules, each proved in NOTES §2: antichain bitsets, value bounds (2.6), root pruning (2.6), exact residue
  filters (2.3–2.5), residue-aware loss bound (2.7), root list completeness (2.10).
  Every run is a tree of resumable tasks with checkpoints (2.8); `complete=1` means the whole tree was covered.
* **`complete_search.cpp`** (shapes with `J = 2, 3, 4`): every main set in the value window, then all completions by
  the classical bounded recursion and an exact two-term solver (README).
* **`plain_search.cpp`** (constructive): semiprime cores plus "fixers" dividing the denominator (README, NOTES §9);
  exhaustive inside its families `F(B, W, J)` (§5), used to find solutions, not for the minimum. Its fixer step has two
  exact solvers: the classical bounded recursion (with a work cap; capped cores are reported) and a new
  meet-in-the-middle solver without cap (NOTES §9.2), gated against each other (`tests/mitm_gate.sh`).
* **Verifiers**: `verify_antichain.py` (Python fractions), `verify_antichain.cpp` (C++, lcm with arbitrary-size integers)
  and `verify_crt.cpp` (C++, a different method: the integer `Σ P/t − P`, `P = Π t`, is shown to be 0 modulo enough
  61-bit primes that their product exceeds its size). Control suite: `tests/verifier_gate.py` (15 kinds of cases, 7,823 lines).
  *Correction (2026-12-22):* `verify_antichain.cpp` used 128-bit integers before, and its parser wrapped silently modulo
  `2^128`; with an element `≥ 2^128` it could reject a valid set or accept an invalid one. No earlier result is affected
  (the 17 sets it had certified have elements of at most 16 digits); it now has no size limit.

Gates passed by the final engine binary (`runs/gates.log`, NOTES §3): exact agreement with plain brute force on small
analogues in every mode (0 mismatches in all runs); the independent list of 48-term semiprime solutions
(48 + 0: exactly 28 sets, 47 + 1: exactly 72 sets); planted solutions in the real value windows (K = 42 and K = 43);
interrupted/resumed runs; root list = brute force over all `n` with at most 3, 4, 5 primes at K = 43 scale;
mutation tests (5 wrong pruning rules of the search, 7 wrong rules of the root enumerator: all rejected).
The gates "38+4, 39+3, 40+2 give no solution", "the twelve known 43-sets are recovered" and
"`./plain_search 47 44 5 400 4` gives 60 sets" concern shapes with `J ≥ 2`, which the new engine does not treat; they
remain gates of `complete_search` / `plain_search` (README) — see §6.

## 4. Speed-up (benchmarks.md)

| case | old method | final engine | speed-up |
|---|---|---|---|
| K = 42, 41 + 1 | ~22 days on 4 cores (estimated from measured throughput; semiprime main sets only) | 264 s (M-first), 87 s (root list) | ~7,000× / ~20,000× |
| K = 42, 42 + 0 with non-semiprime elements | not feasible (> 10^6 sets `X`) | 0.5 s | — |
| K = 43, 42 + 1 | M-first engine: 9 ppm in 520 s (ETA of the order of 10^2–10^3 days) | root list: 5,427 s | ~10^4× |
| constructive search, the 8 heaviest cores (`B = 83`) | bounded recursion: none of the 8 finished in 540 s×4 (cap 10^11) | meet in the middle: 106 s×4 for all 8 | > 40× (lower bound) |

## 5. Enumeration of all minimal solutions (Goal 2): what is and is not proved

**Proved:** a 43-element solution has exactly 2, 3, 4 or 5 elements `> 1140`.

**Not proved:** that `solutions_min.txt` is the complete list. For the shapes with 2..5 large elements I found no exact
method that fits this machine: the main-set-first method would need about 45 days (41 + 2), 1 day (40 + 3), 25 days
(39 + 4) of 4-core time for the semiprime main sets alone and has no solver for 38 + 5, and the pruning that makes the
new engine fast is specific to a single large element (NOTES §8 gives the estimates and the reasons). This is the one
hard blocker of the job.

`solutions_min.txt` therefore contains **all 43-element solutions known**, one per line, elements ascending, lines
sorted lexicographically (as integer sequences): **42,148** sets. They come from three sources:

* 17 sets from the constructive search `plain_search` of this repository (`runs/solutions_plain_search.txt`);
* 40,046 sets from an external list supplied by the repository owner on 2026-12-22 (not produced by the programs here;
  the search method is not documented here). 11 of the 17 sets above are in it, 6 are not. NOTES §10 has the checks
  and the provenance;
* 2,096 new sets from the searches `more_search.py` (structured completion of a fixed small part, exact C++
  two-term step) and `reseed.py` (all siblings of a known set: its last one or two large elements re-solved completely),
  NOTES §11; list in `runs/solutions_more_search.txt`.

`runs/solutions_not_in_external.txt` holds the 2,102 sets that are not in the external list; removing them from
`solutions_min.txt` gives back the external file byte for byte.

| elements `> 1140` | 0, 1 | 2 | 3 | 4 | 5 | ≥ 6 |
|---|---|---|---|---|---|---|
| known sets | 0 (proved: none exist) | 2 | 202 | 41,529 | 415 | 0 (proved: none exist) |

The external list is an independent test of the results above, and it agrees with them: no set has a shape that was proved
impossible, no element is a prime power, and every set of it that lies in one of the exhausted families below was already
among the 17 (`tests/classify_solutions.py`).

The search `plain_search` is exhaustive inside explicitly defined families: *cores* of `43 − J` squarefree
semiprimes `p·q` with `p < q ≤ B` whose reciprocal sum lies in `[1 − 1/W, 1)`, completed by `J` squarefree *fixers* with
at least three prime factors that divide the denominator `D` of the residue `ρ = 1 − Σ_core` (fixers `≤ 10^30`).

| family | result (exhaustive inside the family) |
|---|---|
| `B = 61`, `J = 4`, full window `W = 285` | exactly the 12 sets known before (`solutions43.txt`) |
| `B = 101`, `J = 4`, window `ρ ≤ 1/3000` | exactly 17 sets: the 12 and 5 new ones (largest prime 67, 71, 79, 83, 97) |
| `B = 101`, `J = 5`, full window `W = 228` | none |

533,181 + 33,855 cores for `B = 101`; the 12 cores on which the standard fixer solver hit its work cap were re-solved
with a new exact meet-in-the-middle solver (NOTES §9.2; gate `tests/mitm_gate.sh`), so no core is left unexhausted.

**The list should not be expected to be complete.** These families are only a tiny part of the solutions: in 42,084 of the
42,148 sets some large element does not divide `D`, i.e. the large elements share prime powers that cancel in their sum,
which `plain_search` does not cover. The external list is itself not complete (it lacks the 6 sets and the 2,096 sets
above), and the list is very unevenly spread: 39,979 sets have the same 39 elements `≤ 1140`, and only 88 different sets
of small elements occur (9 of them are new, with 31 sets). The new searches found fewer and fewer sets the longer they ran
(NOTES §11.4), which says only that the neighbourhood of the known sets is nearly exhausted *for these methods*, not that
few solutions remain. The true number of 43-element solutions is therefore **at least 42,148 and unknown**.

## 6. What is still assumed / not independently re-proved

1. **Shapes with `J ≥ 2` for `K ≤ 42`** (K = 42: 38+4, 39+3, 40+2; K = 41: J = 2, 3; K = 40: J = 2) rest on
   `complete_search.cpp` and `xsets.py` (previous work, re-run here only for K = 40, 41). They were validated on the
   known 43-element sets and by `resolve_two.py`, but not by a second independent program; the new engine covers
   `J ≤ 1` only.
2. **Completeness of the list of 43-element solutions** is not proved (§5).
3. Correctness of the computations relies on the programs as written; no formal (Lean) proof was attempted (deferred
   at the user's request).

Nothing else is assumed; in particular neither the lower bound 42 nor the semiprime theorem.

## 7. CPU time

| part | wall time × threads |
|---|---|
| K = 42, J = 2, 3, 4 (`complete_search`, previous runs) | 750 s×4 + 934 s×3 + 109 s×4 + 1,255 s×3 + 1,786 s×4 ≈ 4.7 thread-h |
| K = 42, J = 1 (engine): M-first / root list | 264 s×4 / 87 s×4 |
| K = 42, J = 0; K = 38..41 (engine + `complete_search`) | < 2 min×4 in total |
| K = 43, J = 0 | 1 s |
| K = 43, J = 1 (root list, 11 chunks) | 5,427 s×4 = 6.0 thread-h |
| constructive searches (`plain_search`) | 20,673 s×4 = 23.0 thread-h for the runs of NOTES §9.3, plus ≈ 3 thread-h (locating/re-solving capped cores, solver gates) |
| search for more 43-element solutions (`more_search.py`, `reseed.py`, NOTES §11), 2026-12-22 | ≈ 6.5 thread-h |
| abandoned/auxiliary runs (K = 43 M-first attempt, cross-check `k42_J1_noprune`, root list v1) | ≈ 2.5 thread-h |
| gates, mutation tests, benchmarks during development | several thread-hours (not all logged) |

**Total for the runs that constitute the proof: about 11.5 thread-hours** (≈ 3 hours on this 4-core machine).
Job timeline: started 2026-12-03 08:15 UTC; minimum settled 12:05 UTC; K = 43 shapes with `J ≤ 1` closed 14:50 UTC.
Constructive searches 15:20–23:20 UTC (one worker restart, resumed from the checkpoints).
All logged runs together: about 45 thread-hours.

## 8. Reproduction

    cd antichain
    g++ -O3 -march=native -pthread -o padic_search padic_search.cpp
    g++ -O2 -pthread -o plain_search plain_search.cpp
    g++ -O2 -pthread -o ac complete_search.cpp
    g++ -O2 -o verify_antichain verify_antichain.cpp
    g++ -O2 -o verify_crt verify_crt.cpp
    g++ -O2 -shared -fPIC -o libmitm2.so mitm2.cpp      # two-term solver used by more_search.py / reseed.py

    # verification of every listed solution (all three must print ALL OK)
    python3 verify_antichain.py solutions_min.txt 43 -q
    ./verify_antichain solutions_min.txt 43 -q
    ./verify_crt solutions_min.txt 43
    python3 tests/verifier_gate.py                                       # controls: defects planted in known solutions
    python3 tests/classify_solutions.py solutions_min.txt runs/solutions_plain_search.txt    # shapes, cross-checks

    # gates
    tests/run_gates.sh                      # appends to runs/gates.log

    # lower bound and K = 42 (each line: repeat until the RESULT line says complete=1)
    UBTABLE=1 ./padic_search 1140 K 0       # K = 2..44: value bounds
    ./run_chunk.sh k42_J0 520 1140 42 0 --threads 4 --budget 10
    ./run_chunk.sh k42_J1 520 1140 42 1 --threads 4 --budget 10
    ./run_chunk.sh k42_J1_rootlist 520 1140 42 1 --rootlist --threads 4 --budget 10
    # (K = 38..41 likewise; J >= 2: ./ac 1140 K J 4, with XFILE=runs/xsets_K_J.txt for the non-semiprime sets, see README)

    # K = 43
    ./run_chunk.sh k43_J0 520 1140 43 0 --threads 4 --budget 10
    ./run_chunk.sh k43_J1_rootlist 520 1140 43 1 --rootlist --threads 4 --budget 10     # 11 chunks of 520 s
    # (to resume from the stored root list: gunzip -k runs/k43_J1_rootlist.root.gz)

    # constructive search (NOTES §9; each ./run_plain.sh line: repeat until it prints "all slices done")
    ./plain_search 61 43 4 600 4                                         # the twelve first solutions (about 11 minutes)
    ./run_plain.sh ps61_J4_full 8 61 43 4 285                            # full window, B = 61: 12 sets
    HYBRID=20000000 ./run_plain.sh ps83_J4_w3000 48 83 43 4 3000         # 16 sets (the stored run used the standard
                                                                         #   solver, then MITM=4 IDS=runs/ps83_J4_w3000.capped
                                                                         #   ./plain_search 83 43 4 3000 1 for the 8 capped cores)
    NEWP=83 HYBRID=20000000 ./run_plain.sh ps97_J4_w3000_new 12 97 43 4 3000     # +1 set
    NEWP=97 HYBRID=20000000 ./run_plain.sh ps101_J4_w3000_new 4 101 43 4 3000    # +0
    HYBRID=20000000 ./run_plain.sh ps97_J5 4 97 43 5 228 ; NEWP=97 HYBRID=20000000 ./run_plain.sh ps101_J5_new 1 101 43 5 228   # none
    tests/mitm_gate.sh ; ALT="HYBRID=2000" tests/mitm_gate.sh            # gates of the exact fixer solver
    python3 tests/sol_to_sets.py --size 43 solutions43.txt runs/ps*.sol  # = runs/solutions_plain_search.txt (17 sets)

    # search for more solutions (NOTES §11; search only, outputs verified with the three verifiers above)
    tests/more_search_gate.sh                                            # C++ = Python two-term solver; outputs valid
    python3 more_search.py PARTS --batch w/4 --out runs/more/NAME --emax 100000 --tmax 2 --emid 1000000000000   # w = 0..3
    ./reseed_loop.sh DIR 30 1000000          # DIR/pool.sorted = DIR/front.txt = the sets to reseed (LC_ALL=C sorted)
