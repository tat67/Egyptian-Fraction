# RESULT — OEIS A101877, a(10) and a(11)

a(n) = least N such that some subset of {1, …, N} has reciprocal sum exactly n.

**Status of this file: DRAFT written during the run (updated 2026-12-04T14:30Z); the job is still running.
The final version replaces this line.**

## 1. Results

| n | result of this job | published before | status |
|---|---|---|---|
| 10 | **22795 ≤ a(10) ≤ 22800**, i.e. a(10) ∈ {22795, 22796, 22797, 22800} | 22792 ≤ a(10) ≤ 22820 | not determined exactly: N = 22795, 22796, 22797 are undecided |
| 11 | **60592 ≤ a(11) ≤ 60639** | 60590 ≤ a(11) ≤ 60639 | not determined exactly: N = 60592 is undecided; the upper bound 60639 is the published one (see §1.2) |

The exact values a(10) and a(11) were **not** reached.  What is proven here (exhaustive exact
searches, no heuristics):

* n = 10: no subset of {1..N} with largest element N and reciprocal sum 10 exists for
  N = 22792, 22793, 22794.  Together with the published lower bound (no solution with largest
  element < 22792, taken as known) this gives a(10) ≥ 22795.
* n = 10: explicit sets with sum exactly 10 and largest element 22800, 22803, 22816, 22820
  (verified with Python fractions) give a(10) ≤ 22800.
* n = 11: no solution with largest element 60590 or 60591, hence a(11) ≥ 60592.

### 1.1 Per-N record, n = 10

"candidate" = N passes the arithmetic filter (N can occur in a set with sum 10 and maximum N);
"gap" = budget − Lagrangian root bound after root tightening, in units of 1/N.

| N | candidate | root gap | result | how / run id |
|---|---|---|---|---|
| < 22792 | – | – | infeasible | published lower bound (taken as known, not re-verified) |
| 22792 | yes | 0.3 | **infeasible** | closed during root tightening; run `n10_N22792_proof` (`runs/n10/N22792.log`) |
| 22793 | yes | 0.54 | **infeasible** | exhaustive search, 251 nodes; run `n10_N22793_proof` (`runs/n10/N22793.log`) |
| 22794 | yes | 1.68 | **infeasible** | exhaustive search: in-tree runs `n10_N22794_run001…017` (160000 nodes, weight 0.2245) + re-rooting ledger `runs/n10/rr22794/` (433 sub-problems, all NONE; driver runs `n10_N22794_rr001…006`); ledger check `python3 runs/rr_verify.py runs/n10/rr22794` |
| 22795 | yes | 2.91 | **undecided** | time-boxed search `runs/n10/rr22795/` (no witness found, proof far out of reach) |
| 22796 | yes | ≈ 4.3 | undecided | – |
| 22797 | yes | 4.23 | undecided | – |
| 22798, 22799, 22801 | no | – | infeasible (cannot be the largest element) | arithmetic filter |
| 22800 | yes | 5.24 | **feasible** | witness `witness_a10.txt` (= `a101877/fast/witnesses/n10_N22800.txt`), run `n10_N22800_run001`, verified |
| 22802 | yes | 4.72 | undecided (irrelevant: > 22800) | – |
| 22803 | yes | 10.2 | feasible | witness `a101877/fast/witnesses/n10_N22803.txt`, verified |
| 22816, 22820 | yes | 13.8, ≈ 12 | feasible | witnesses in `a101877/fast/witnesses/`, verified |

### 1.2 Per-N record, n = 11

| N | candidate | root gap | result | how / run id |
|---|---|---|---|---|
| < 60590 | – | – | infeasible | published lower bound (taken as known) |
| 60590 | yes | < 0 after round 2 | **infeasible** | closed during root tightening; run `n11_N60590_run001` (`runs/n11/N60590.log`) |
| 60591 | yes | 0.89 | **infeasible** | re-rooting ledger `runs/n11/rr60591/` (3 tasks, ≈ 430 nodes, all NONE); run `n11_N60591_rr001` |
| 60592 | yes | 2.09 | **undecided** | `runs/n11/rr60592/` (stopped; 14 of 63 sub-problems closed) |
| 60593 … 60638 | 27 candidates | – | undecided | not attempted (order rule: 60592 first) |
| 60639 | yes | 36.3 | (see below) | witness search `runs/n11/N60639.log` |

### 1.3 Witness files

* `witness_a10.txt`: 16332 integers, ascending, one per line; largest element 22800; reciprocal sum
  exactly 10.  It is the witness of the best **upper bound**, not a proven minimum.
* `witness_a11.txt`: see the final version of this file.

Verifier (independent of the solver, Python `fractions` and an lcm identity):
`python3 a101877/fast/verify_witness_fractions.py 10 22800 witness_a10.txt` → PASS.

## 2. Algorithms and why they are exact (summary; full text in NOTES.md)

1. **Exclusion form** (NOTES §1): U = candidates ≤ N, S = U \ E; E must have reciprocal sum
   Δ = Σ_U 1/x − n exactly.  Necessary conditions: one residue condition per prime power.
2. **Lagrangian decomposition, one block per prime** with an exact level DP per block (NOTES §1–2);
   integer multipliers, 2^-48 fixed point with rounding in the safe direction, so every bound is a
   rigorous lower bound; 64-bit overflow is excluded by the multiplier bound of NOTES §6.4.
3. **Option lists, joins, root tightening, reduced-cost fixing** (NOTES §2.3): all remove only
   configurations whose bound exceeds the budget.
4. **Dominance (R9) and equal-sum classes (R3)**: remove only non-canonical solutions (a solution
   with an exact equal-sum exchange that is "better"); the canonical solution always survives.
5. **Branch and bound** on single elements; a leaf solution is checked with exact integer
   arithmetic in the solver and afterwards by the independent verifier.
6. **Re-rooting** (NOTES §7): open nodes become independent sub-problems (fix files); the ledger
   proves infeasibility when every sub-problem ends NONE.
7. Engine improvements (NOTES §6): incremental level-profile DP cache, deflected subgradient with
   exact zero-sum integer rounding, relation cache — all re-gated.

Validation gates (NOTES §4, §6.4, §7.4–7.6; logs `runs/gates/`): a(1..9) reproduced including
infeasibility of a(n) − 1; brute force on random small targets; complete enumeration for n ≤ 6;
differential tests of three configurations (thousands of instances); cross-check mode `incr=3`;
split test for the sub-problem mechanism (thousands of sub-problems); 0 mismatches in the final builds.

## 3. Speed-up over the baseline (details: benchmarks.md)

| instance | baseline `a101877_v2` | this job |
|---|---|---|
| N = 22792 (proof) | 10.2 min | 17 s |
| N = 22793 (proof) | not finished in 49 min | 24 s |
| N = 22794 (proof) | not finished (40 min, 1980 nodes, no measurable progress) | proven: 14.8 cpu-hours |
| N = 22803 (witness) | not found | 428 nodes, 351 cpu-s |
| N = 60591 (proof) | – | 0.68 cpu-h |
| one Lagrangian pass at N ≈ 22800 | 17 ms | 0.1–0.6 ms |

## 4. Reproduction

```
cd a101877/fast && make                # builds ./ef (g++ -O3 -march=native -fopenmp -pthread)
tests/gates.sh ./ef /tmp/g 4           # gate 1: a(1..9)
python3 tests/differential.py ./ef 3 61 6 ; python3 tests/split_test.py ./ef 14 11 7
./ef witness 10 22792 threads=4        # NONE
./ef witness 10 22793 threads=4        # NONE
# N = 22794: in-tree search to a checkpoint, then the re-rooting driver
runs/loop.sh 10 22794 1 17 535         # (17 chunks; any number works)
python3 runs/rr_driver.py init runs/n10/rr22794 10 22794 runs/n10/N22794
python3 runs/rr_driver.py run  runs/n10/rr22794 budget=100000 workers=4 relcache=$PWD/runs/n10/rr22794/relations.bin
python3 runs/rr_verify.py runs/n10/rr22794
# N = 60591 from scratch
python3 runs/rr_driver.py init runs/n11/rr60591 11 60591 -
python3 runs/rr_driver.py run  runs/n11/rr60591 budget=100000 workers=4 relcache=$PWD/runs/n11/rr60591/relations.bin
./ef witness 10 22803 threads=4        # FOUND; then verify_witness_fractions.py 10 22803 <file>
```
(The search order is not deterministic with several threads, so node counts and the shape of a
ledger differ from run to run; the answers do not.)

## 5. Remaining assumptions

* The published lower bounds (no solution with largest element < 22792 for n = 10, < 60590 for
  n = 11) are taken as known; they were not re-verified here.
* The infeasibility proofs are computer proofs: they rest on the correctness of
  `a101877/fast/ef.cpp` + `core.h` (validated by the gates above, not formally verified) and of the
  hardware/compiler.  The witnesses do not rest on anything: they are checked independently.
* a(10) and a(11) themselves remain open within the intervals of §1.

## 6. Resource usage

(Filled in at the end of the job from `runs/usage.md`, `runs/cpu_time.csv`, `runs/token_usage.py`.)
