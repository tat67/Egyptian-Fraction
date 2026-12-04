# Benchmarks: baseline (v2) versus the new solver (`a101877/fast/ef`)

Machine: the job's cloud container, 4 cores (`nproc` = 4), g++ -O3 -march=native -fopenmp.
All times are wall-clock unless marked "cpu".  "gap" is the root gap (budget − Lagrangian bound)
in units of one element cost 1/N after root tightening; a negative gap means "closed at the root".
Every benchmark run of the new solver is recorded with its CPU time in `runs/cpu_time.csv`.

## 1. Baseline

Baseline = the repository's previous solver `a101877/a101877_v2.cpp` (Lagrangian branch and bound on
the full model, one core).  Figures are the ones recorded in `a101877/README.md` and
`a101877/runs/v2_n10/` before this job:

| instance | v2 result | v2 nodes | v2 time (1 core) |
|---|---|---|---|
| `witness 10 22792` | NONE | 643 | 10.2 min |
| `witness 10 22793` | undecided (stopped) | 2955 | 49 min |
| `witness 10 22794` | undecided (stopped) | 1980 | 40 min |
| `witness 10 22820` | FOUND | 860 | 21.5 min |
| one Lagrangian pass at N ≈ 22800 (measured in this job) | – | – | 17 ms |

## 2. New solver on the fixed sample of N near a(10)

Sample fixed at the start of benchmarking: N ∈ {22792, 22793, 22794, 22803, 22816, 22820}.

| instance | result | nodes | wall | cpu | run id / log |
|---|---|---|---|---|---|
| `witness 10 22792` (4 threads) | NONE (closed during root tightening) | 1 | 17.3 s | 54.9 s | `n10_N22792_proof` |
| `witness 10 22793` (4 threads) | NONE (exhaustive) | 251 | 23.5 s | 67.9 s | `n10_N22793_proof` |
| `witness 10 22794` (4 threads) | undecided, gap 1.68 | 22195 in 420 s (≈ 55 nodes/s) | – | – | development run (scratch) |
| `witness 10 22803` (4 threads, earlier build) | FOUND | 8548 | 405.9 s | 1338 s | development run; witness in `a101877/fast/witnesses/` |
| `witness 10 22816` (4 threads, earlier build) | FOUND | 742 | 63.1 s | 211.7 s | development run; witness in `a101877/fast/witnesses/` |
| `witness 10 22820` (3 threads) | FOUND | 2039 | 221.7 s | 602.4 s | `gate2_n10_N22820` |
| one Lagrangian pass (compact model, 1 core) | – | – | 0.3–0.6 ms | – | – |

Speed-ups over the baseline on identical instances:

* 22792 (proof): 10.2 min → 17.3 s: **35× wall** (11× in cpu time).
* 22793 (proof): not finished in 49 min → 23.5 s: **> 125× wall** (> 43× cpu).
* 22820 (witness): 21.5 min → 3.7 min wall (2.1× cpu; witness searches depend on luck of the dive).
* per pass: 17 ms → 0.3–0.6 ms (**30–55×**), from the compact model (fixed elements compiled out,
  list blocks instead of DP blocks).
* New decided instances that the baseline had left open: 22793 (infeasible), 22803 and 22816
  (feasible).

## 3. ETA for Phase 2 and what was done about it

(Written at the end of Phase 1 and kept as it was; the measured outcome is in §4–§7.  The gap of 22795
was later measured as 2.91 with the final root tightening.)

Root gaps of the remaining candidates for n = 10 (after root tightening):

| N | 22794 | 22795 | 22796 | 22797 | 22800 | 22802 |
|---|---|---|---|---|---|---|
| gap (elements) | 1.68 | ≈ 3.2 | ≈ 4.3 | 4.23 | 5.24 | 4.72 |

(22798, 22799, 22801 are excluded by the candidate filter.)

* For gaps ≲ 0.6 the proof takes seconds (22792, 22793).
* At N = 22794 the tree grows far faster than it closes: the fraction of the tree finished after
  22195 nodes is ~4·10⁻⁴ and falling per node as the search goes deeper (earlier build: 27710 nodes
  for 4.2·10⁻⁴), i.e. an **ETA of ≥ 10⁷–10⁸ nodes ≈ 2–20 days** on this machine for N = 22794 alone,
  with no guarantee, and exponentially worse for the larger gaps.  This is far too long, so further
  ideas were tried (protocol step 6): root tightening rounds, joins of list blocks, the dominance
  rule (R9) with exact equal-sum classes, strong-branching experiments, and an analysis of the LP
  degeneracy (NOTES.md §2.4, §3).  They brought 22793 from "not solvable" to 24 s and reduced the
  22794 gap from 1.93 to 1.68, but did not remove the fundamental weakness (the Lagrangian/LP bound
  ignores residue conditions modulo small prime powers).
* Witness searches: cost grows roughly ×2 per unit of gap lost (742 nodes at gap 13.8, 2039 at
  gap ≈ 12, 8548 at gap 10.2).  At the gaps of the open candidates (≤ 5.3) a witness, if one
  exists, would be expected only after 10⁵–10⁶ nodes (hours per N), again without guarantee.

Decision (recorded in NOTES.md): run Phase 2 in increasing order of N with time-boxed, checkpointed
attempts; report every N as "infeasible (proof run)", "feasible (witness)" or "undecided", and
report the resulting rigorous bounds if the exact value cannot be reached.

## 4. Engine progress during Phase 2 (all changes exact and re-gated; NOTES.md §6, §7)

Measured on N = 22794 (the hard instance), 4 cores.

| step | measurement | effect |
|---|---|---|
| per-node effort 60/25/4 → 200/80/16 passes | one 9-min chunk: done fraction 5.7e-2 → 1.26e-1 instead of ≈ +1e-2 | ≥ 4× less total work |
| incremental evaluation + level-profile DP cache (`incr=2`) | 8 fixed test subtrees, identical trees node for node | 2.25× faster passes |
| deflected subgradient (`cfm=1`, γ = 1.5, target = budget) | same 8 subtrees: 100535 passes instead of 259274 | 2.6× less work |
| all three together | N = 22793 (proof): 251 nodes → 22 nodes; a(9) = 8498 witness: 6133 → 102 nodes | – |
| re-rooting of open nodes (`runs/rr_driver.py`) | a depth-3 open node of weight 1/8: in-tree ≈ 30 min extrapolated (3.5 % in 60 s) → closed in 111 cpu-s as a new root problem | ≥ 15× on that node |
| relation cache (`relcache=`) | dominance relations per sub-problem: 12–43 s → < 0.1 s (computed once: 130 s) | sub-problem overhead 36–70 cpu-s → 13–45 cpu-s |

Progress on N = 22794 ("done" = weight of the closed part of the search tree, root = 1):

| time (UTC) | method | done | cpu-hours used on this N |
|---|---|---|---|
| 05:35–06:40 | in-tree search, original settings | 0.057 | ≈ 3.6 |
| 06:40–08:40 | in-tree search, improved engine (chunks 009–017) | 0.2245 | 7.35 |
| 08:41–09:07 | re-rooting driver (first 26 min, 74 tasks, 41 closed) | 0.533 | + 1.24 |

(The weight measure is very uneven: the shallow siblings carry most of the weight but little of the work.)

## 5. Driver policy benchmark (recorded sub-problem t194 of the N = 22794 ledger, 2 workers, build b6)

| slice (s) | split rule | tasks | total cpu-s |
|---|---|---|---|
| 60 | heavy nodes of depth ≤ dmin+4 (`rel=4`) | 14 | **795** |
| 120 | `rel=4` | 10 | 861 |
| 20 | `rel=4` | 41 | 1186 |
| 20 | all open nodes (`rel=30`) | 77 | 1891 |

Every run ends with the same answer (all tasks NONE).  Short slices create too many sub-problems
(each pays 13–45 cpu-s of root work); the setting of the first line is used everywhere.

## 6. Cost of the decided instances (final tools)

| instance | root gap (elements) | result | work |
|---|---|---|---|
| n = 10, N = 22792 | 0.3 | infeasible | 17 s (closed during root tightening) |
| n = 10, N = 22793 | 0.54 | infeasible | 24 s, 251 nodes (22 nodes with the final engine) |
| n = 10, N = 22794 | 1.68 | infeasible | 7.35 cpu-h in-tree (160000 nodes, 22 % of the weight) + 7.41 cpu-h re-rooting (433 tasks) |
| n = 11, N = 60590 | < 0 after round 2 | infeasible | 304 s |
| n = 11, N = 60591 | 0.89 | infeasible | 0.68 cpu-h (of which 0.47 cpu-h for the one-time relation cache), 3 tasks, ≈ 430 nodes |

Outlook measured on the next instances: N = 22795 has root gap 2.91 (10160 free elements); its
sub-problems at re-rooting levels 1–4 still have gaps ≈ 2.1, 1.9, 1.9, 1.7, i.e. each of the ≈ 20
level-1 sub-problems is a search of the size of the whole N = 22794 instance.  N = 60592 has root
gap 2.09 with 23630 free elements.  With the measured growth (≈ ×1000 work per +1.1 in the gap
between N = 22793 and N = 22794) a full proof for either instance is out of reach on 4 cores
(hundreds to thousands of cpu-hours); only a witness can decide them in reasonable time.

## 7. Witness searches (dives)

A dive is the same exhaustive search, stopped at the first exact solution.  "default" = proof
configuration (dominance clauses and canonicalisation on); "witness configuration" =
`nodom=1 nocanon=1` (NOTES.md §8).  Depth = number of branchings on the path to the witness.

| instance | root gap | configuration | result | nodes | cpu |
|---|---|---|---|---|---|
| n = 10, N = 22820 | 19.7 (12 after tightening) | `nodom=1`, 3 threads | FOUND | 2039 | 602 s |
| n = 10, N = 22816 | 13.8 | default, 4 threads (Phase-1 build) | FOUND | 742 | 212 s |
| n = 10, N = 22803 | 10.2 | default, 4 threads (Phase-1 build) | FOUND | 8548 | 1338 s |
| n = 10, N = 22803 | 10.2 | default, 4 threads (final build) | FOUND | 428 | 351 s |
| n = 10, N = 22800 | 5.24 | default, 2 threads | **FOUND** (new upper bound) | 714 | 491 s |
| n = 10, N = 22800 | 5.24 | witness configuration, 2 threads | FOUND | 214 | 150 s |
| n = 10, N = 22802 | 4.72 | default, 2 threads | undecided | 997 | 590 s |
| n = 10, N = 22797 | 4.23 | default / witness configuration | undecided | ≈ 2700 / 4465 | ≈ 0.4 / 0.56 cpu-h |
| n = 10, N = 22796 | 4.3 | default / witness configuration | undecided | ≈ 2700 / 4152 | ≈ 0.4 / 0.56 cpu-h |
| n = 10, N = 22795 | 2.91 | re-rooting ledger (proof configuration) | undecided | ≈ 10⁵ | 2.04 cpu-h |
| n = 10, N = 22795 | 2.91 | witness configuration: in-tree + probe ledger | undecided | 2912 + 83 probes | 0.36 + 1.25 cpu-h |
| n = 11, N = 60639 | 36.3 | `nodom=1`, 4 threads | **FOUND** (gate 2) | 9049 (depth 2394) | 3.35 cpu-h |
| n = 11, N = 60600 | 5.21 | witness configuration, 4 threads | undecided | 3001 | 1.34 cpu-h |
| n = 11, N = 60610 | 12.15 | witness configuration, 4 threads | undecided | ≈ 3300 (stuck at depth ≈ 363) | 1.7 cpu-h |
| n = 11, N = 60630 | 31.18 | witness configuration, 1 thread | **FOUND** (new upper bound) | 792 (no dead end) | 0.34 cpu-h |
| n = 11, N = 60625 | 29.49 | witness configuration, 1 thread | undecided | 3341 (408 dead ends at depth ≈ 2535) | 1.23 cpu-h |
| n = 11, N = 60620 | 26.61 | witness configuration, 1 thread | undecided | 3550 (339 dead ends at depth ≈ 2911) | 1.23 cpu-h |
| n = 11, N = 60619 | 25.81 | witness configuration, 1 thread | undecided | 2839 (680 dead ends at depth ≈ 1505) | 1.11 cpu-h |
| n = 11, N = 60619 | 25.81 | `nodom=1` (canonicalisation on), 1 thread | **FOUND** (new upper bound) | 1368 (291 dead ends) | 0.53 cpu-h |
| n = 11, N = 60619, 60620 | – | witness configuration with `branch=4`; 60620 also `nodom=1` | stopped when 60619 was found | 2600, 2400, 1460 | 0.54 cpu-h each |

Observations:

* A dive either reaches a witness with little backtracking or gets stuck backtracking near the
  bottom of the tree.  Getting stuck says nothing about feasibility: at N = 60619 the first
  dive was stuck after 680 dead ends, and a second dive with a different configuration found a
  witness.  Changing the configuration (a different path from the top) is worth more than
  continuing a stuck dive.  The instances where every dive got stuck (22795–22797, 22802, 60600,
  60610, 60620, 60625) stay undecided: a proof needs the full tree.
* At large gaps (≥ 25 at n = 11) the dive meets no dead end but is long, because reduced-cost
  fixing does nothing and every level fixes only a handful of elements: ≈ 2400 levels at
  ≈ 1.3 cpu-s per level for N ≈ 60600.  One thread is as fast as four here (the other threads
  dive from top-level siblings).
