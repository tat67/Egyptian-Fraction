# RESULT — OEIS A101877, a(10) and a(11)

> **2026-12-22 update.** The [later computation](a101877/README.md) proves **a(10) = 22795** and **a(11) = 60593**. See the [proofs, witnesses and replay instructions](a101877/exact/README.md). The report below records the 2026-12-04 job.

a(n) = least N such that some subset of {1, …, N} has reciprocal sum exactly n.
Job of 2026-12-04 (start 03:04:16Z); details of every decision in `NOTES.md`, measurements in
`benchmarks.md`, accounting in `runs/usage.md`.

## 1. Results

| n | result of this job | bounds given at the start | status |
|---|---|---|---|
| 10 | **22795 ≤ a(10) ≤ 22800**, i.e. a(10) ∈ {22795, 22796, 22797, 22800} | 22792 ≤ a(10) ≤ 22820 | **not determined exactly** |
| 11 | **60592 ≤ a(11) ≤ 60619** | 60590 ≤ a(11) ≤ 60639 | **not determined exactly** |

Neither value was determined.  What was established, all of it exact:

* **Lower bounds (exhaustive searches, no heuristics).**  No set with reciprocal sum 10 and largest
  element 22792, 22793 or 22794 exists; none with sum 11 and largest element 60590 or 60591.
  With the bounds given at the start (nothing below 22792 resp. 60590; both are covered by root
  certificates in `a101877/certificates/`, re-checked independently, see §5) this gives
  a(10) ≥ 22795 and a(11) ≥ 60592.
* **Upper bounds (explicit sets, checked with exact rational arithmetic by an independent
  verifier).**  A set with sum exactly 10 and largest element 22800 (`witness_a10.txt`) and a set
  with sum exactly 11 and largest element 60619 (`witness_a11.txt`).  Further verified sets:
  n = 10 at 22803, 22816, 22820; n = 11 at 60630, 60639 (`a101877/fast/witnesses/`).
* 22798 and 22799 cannot be the largest element of a solution (arithmetic filter), so the only
  values left for a(10) are 22795, 22796, 22797 and 22800.

Why it stops here: the first undecided instances (N = 22795 for n = 10, N = 60592 for n = 11) have
a gap between the budget and the Lagrangian bound of 2.9 resp. 2.1 elements.  The measured cost of
a complete proof grows by about three orders of magnitude per unit of that gap (22793: gap 0.54,
24 s; 22794: gap 1.68, 14.8 cpu-hours).  A proof for N = 22795 would take thousands of cpu-hours
on the 4 cores of this job, and no witness for it turned up in the searches listed below.  It is
reported as *undecided*, not as infeasible.

### 1.1 Per-N record, n = 10

"candidate" = N passes the arithmetic filter (N can be the largest element of a solution at
all).  "gap" = budget − Lagrangian root bound after root tightening, in units of 1/N (one
element).  Run ids refer to `runs/cpu_time.csv`; logs are `runs/n10/N<N>*.log`.

| N | candidate | gap | result | proof run / witness |
|---|---|---|---|---|
| < 22792 | – | – | infeasible | root certificate `a101877/certificates/cert_n10_K22791.txt` (no S ⊆ [1..22791]), checked by `a101877/verify_bounds.py` |
| 22792 | yes | 0.3 | **infeasible** | closed during root tightening; proof run `n10_N22792_proof` |
| 22793 | yes | 0.54 | **infeasible** | exhaustive search, 251 nodes; proof run `n10_N22793_proof` |
| 22794 | yes | 1.68 | **infeasible** | exhaustive search in two parts: in-tree runs `n10_N22794_run001…017` (160000 nodes, 22.4 % of the tree) and the re-rooting ledger `runs/n10/rr22794/` for the remaining 42 open nodes (433 sub-problems, 810 solver calls, every one ends NONE; driver runs `n10_N22794_rr001…006`).  Bookkeeping check: `python3 runs/rr_verify.py runs/n10/rr22794` |
| 22795 | yes | 2.91 | **undecided** | proof configuration: ledger `runs/n10/rr22795/` (301 sub-problems, 75 closed, 0.7 % of the tree, 2.04 cpu-h).  Witness configuration: runs `n10_N22795_run101…103` (2912 nodes) and probe ledger `runs/n10/rr22795w/` (67 sub-problems, 127 probe slices, 2.0 cpu-h).  No witness |
| 22796 | yes | 4.3 | **undecided** | dives `n10_N22796_run001…003` (default) and `…run101…106` (witness configuration, 4152 nodes).  No witness |
| 22797 | yes | 4.23 | **undecided** | dives `n10_N22797_run001…003` and `…run101…106` (4465 nodes).  No witness |
| 22798, 22799 | no | – | infeasible (cannot be the largest element) | arithmetic filter (`./dumpU 10 N`) |
| 22800 | yes | 5.24 | **feasible** | witness `witness_a10.txt`; run `n10_N22800_run001` (714 nodes); verified |
| 22801 | no | – | – | – |
| 22802 | yes | 4.72 | undecided (not needed) | one dive, 997 nodes |
| 22803 | yes | 10.2 | feasible | witness `a101877/fast/witnesses/n10_N22803.txt`; verified |
| 22816, 22820 | yes | 13.8, 19.7 | feasible | witnesses in `a101877/fast/witnesses/`; verified |

### 1.2 Per-N record, n = 11

Candidates in [60590, 60639]: 60590, 60591, 60592, 60593, 60598, 60599, 60600, 60602, 60604, 60605,
60606, 60608, 60609, 60610, 60613, 60615, 60619, 60620, 60621, 60622, 60624, 60625, 60627, 60628,
60629, 60630, 60632, 60634, 60635, 60636, 60639; every other N in the interval cannot be the
largest element of a solution.

| N | gap | result | proof run / witness |
|---|---|---|---|
| < 60590 | – | infeasible | root certificate `a101877/certificates/cert_n11_K60589.txt` (no S ⊆ [1..60589]), checked by `a101877/verify_bounds.py` |
| 60590 | < 0 after round 2 | **infeasible** | closed during root tightening; proof run `n11_N60590_run001` |
| 60591 | 0.89 | **infeasible** | re-rooting ledger `runs/n11/rr60591/` (3 sub-problems, ≈ 430 nodes, all NONE); proof run `n11_N60591_rr001`; check with `runs/rr_verify.py` |
| 60592 | 2.09 | **undecided** | ledger `runs/n11/rr60592/` (63 sub-problems, 14 closed, 3.7 % of the tree, 1.58 cpu-h); no witness |
| 60593, 60598, 60599 | – | undecided | not attempted |
| 60600 | 5.21 | undecided | dive `n11_N60600_run001…006` (3001 nodes); no witness |
| 60602 … 60609 | – | undecided | not attempted |
| 60610 | 12.15 | undecided | dive `n11_N60610_run001…007` (≈ 3300 nodes, backtracking at depth ≈ 363); no witness |
| 60613, 60615 | 12.11, 12.92 | undecided | root bound only |
| 60619 | 25.81 | **feasible** | witness `witness_a11.txt` (= `a101877/fast/witnesses/n11_N60619.txt`); run `n11_N60619_c_run001` (`nodom=1`, one thread, 1368 nodes); verified.  A first dive in the witness configuration (runs `n11_N60619_run001…008`, 2839 nodes) had not found one |
| 60620 | 26.61 | undecided (not needed) | dives `n11_N60620_run001…009` (3550 nodes) and two more configurations; no witness |
| 60621, 60622, 60624 | – | not needed | – |
| 60625 | 29.49 | undecided (not needed) | dive `n11_N60625_run001…009` (3341 nodes); no witness |
| 60627, 60628, 60629 | – | not needed | – |
| 60630 | 31.18 | feasible | witness `a101877/fast/witnesses/n11_N60630.txt`; runs `n11_N60630_run001…003` (792 nodes); verified |
| 60632, 60634, 60635, 60636 | – | not needed | – |
| 60639 | 36.3 | feasible | witness `a101877/fast/witnesses/n11_N60639.txt`; runs `n11_N60639_run001…013` (9049 nodes); verified (the bound known before) |

### 1.3 Witness files and the verifier

* `witness_a10.txt`: 16332 integers, ascending, one per line; largest 22800; reciprocal sum exactly 10.
* `witness_a11.txt`: 44423 integers, ascending, one per line; largest 60619; reciprocal sum exactly 11.

Both are witnesses of the best **upper bounds**, not of proven minima.

```
python3 a101877/fast/verify_witness_fractions.py 10 22800 witness_a10.txt     # PASS
python3 a101877/fast/verify_witness_fractions.py 11 60619 witness_a11.txt     # PASS
```

The verifier shares no code with the solver: it checks that the entries are distinct positive
integers in ascending order with the stated maximum and that Σ 1/s equals n, once with Python
`fractions.Fraction` and once as the integer identity Σ L/s = n·L with L = lcm of the set.

## 2. Algorithms and why they are exact

Full text with the justification of every pruning rule: `NOTES.md` §1–§2 (model and rules), §6
(engine), §7 (re-rooting).  Summary:

1. **Exclusion form.**  U = the candidates ≤ N, Δ = Σ_{x∈U} 1/x − n.  A solution is U minus a set E
   with Σ_{x∈E} 1/x = Δ exactly.  Elements that cannot occur in any solution (prime-power filter)
   are removed beforehand; this is where "N is not a candidate" comes from.
2. **Lagrangian decomposition into one block per prime.**  For each prime p the elements divisible
   by p must satisfy a residue condition modulo a power of p.  Each block is solved exactly by
   a dynamic programme over valuation levels (or by an explicit option list when few options are
   left); elements shared by several blocks are coupled by integer multipliers.  The sum of the
   block minima is a lower bound on the cost of any admissible E.  It is computed in 64-bit
   integer fixed point with rounding in the safe direction, and a bound on the multipliers
   excludes overflow (NOTES §6.4).  If the bound exceeds Δ the node has no solution.
3. **Reduced-cost fixing, option lists, joins, root tightening.**  Each removes only
   configurations whose own lower bound exceeds Δ.
4. **Dominance (R9) and equal-sum canonicalisation (R3).**  Among all solutions the canonical
   one (largest E, then smallest element sum) is kept; a rule removes a configuration only if an
   exact equal-reciprocal-sum exchange turns it into a better one.  Used for proofs only.
5. **Branch and bound** on single elements (x ∈ E / x ∉ E); both children are always explored
   unless closed by a bound or a filter.  A leaf is accepted only after an exact integer check.
6. **Re-rooting ledger** (`runs/rr_driver.py`): an open node is written as a list of element
   fixings and solved as an instance of its own (new root bound, lists, clauses).  The open
   nodes of a search always partition the unexplored part, the fixings are valid in the subtree,
   and the canonical solution of the whole instance survives every rule in every sub-problem;
   hence "every sub-problem ends NONE" proves the instance infeasible.  `runs/rr_verify.py`
   checks the bookkeeping (all closed, weights add up to 1, fix files present with SHA-256).
7. **Witness dives** use the same search with the canonical rules switched off
   (`nodom=1 nocanon=1`), which keeps every solution in the tree.  Nothing is concluded from a
   dive that fails; a set that is found is verified independently.

**Validation gates** (logs in `runs/gates/`, description NOTES §4, §6.4, §7.4–7.6):
all of a(1) … a(9) reproduced, including infeasibility of every a(n) − 1 and a verified witness
at a(n); witnesses at the bounds known before, 22820 and 60639; agreement with an independent
brute force on random small targets and with complete enumeration for n ≤ 6; differential tests
between the solver's configurations; a split test for the sub-problem mechanism (forced splits,
recursive sub-problems).  Totals for the builds used in production: several thousand instances and
more than 3600 sub-problems, 0 mismatches.  One real bug (multiplier rounding in the deflected
subgradient) was caught by these gates before any production use (NOTES §6.4).

No instance is called infeasible on the basis of a time-out, a sample or a heuristic.

## 3. Speed-up over the baseline

Baseline: the repository's previous solver `a101877/a101877_v2.cpp`.  Details: `benchmarks.md`.

| instance | baseline | this job |
|---|---|---|
| N = 22792, proof | 10.2 min | 17 s (35×) |
| N = 22793, proof | not finished in 49 min | 24 s (> 125×) |
| N = 22794, proof | not finished (40 min, no measurable progress; estimated ≥ days) | 14.8 cpu-hours, proven infeasible |
| N = 60591, proof | – | 0.68 cpu-hours |
| N = 22820, witness | 21.5 min | 3.7 min |
| N = 22803, 22800, witnesses | not found | 351 cpu-s, 150–491 cpu-s |
| N = 60630, 60619, witnesses (n = 11, new upper bounds) | – | 0.34 and 0.53 cpu-hours |
| one Lagrangian pass, N ≈ 22800 | 17 ms | 0.1–0.6 ms |

Inside this job the engine itself became ≈ 10× faster on the N = 22794 search between the first
and the final build (per-node effort, incremental level-profile DP cache, deflected
subgradient), and the re-rooting ledger closed the remaining 78 % of that tree in the same CPU
time as the first 22 %.

## 4. Reproduction

```
cd a101877/fast
g++ -O3 -march=native -fopenmp -pthread -o ef ef.cpp          # solver
tests/gates.sh ./ef /tmp/gates 4                              # gate 1: a(1..9)
python3 tests/differential.py ./ef 3 61 6                     # differential test (seed 61)
python3 tests/split_test.py ./ef 14 11 7                      # sub-problem mechanism (seed 11)
./ef witness 10 22792 threads=4                               # NONE
./ef witness 10 22793 threads=4                               # NONE
cd ../..
# N = 22794: in-tree search to a checkpoint, then the re-rooting driver, then the ledger check
runs/loop.sh 10 22794 1 17 535 nodeiters=200 reiters=80 rounds=16
python3 runs/rr_driver.py init runs/n10/rr22794 10 22794 runs/n10/N22794
python3 runs/rr_driver.py run  runs/n10/rr22794 budget=100000 workers=4 relcache=$PWD/runs/n10/rr22794/relations.bin
python3 runs/rr_verify.py runs/n10/rr22794
# N = 60591 from scratch
python3 runs/rr_driver.py init runs/n11/rr60591 11 60591 -
python3 runs/rr_driver.py run  runs/n11/rr60591 budget=100000 workers=4 relcache=$PWD/runs/n11/rr60591/relations.bin
python3 runs/rr_verify.py runs/n11/rr60591
# witnesses
(cd a101877/fast && ./ef witness 10 22800 threads=2 nodom=1 nocanon=1)        # FOUND ... S=...
(cd a101877/fast && ./ef witness 11 60619 threads=1 nodom=1 tlimit=3000)   # FOUND after 1368 nodes (≈ 32 min; one thread is deterministic)
python3 a101877/fast/verify_witness_fractions.py 10 22800 witness_a10.txt
python3 a101877/fast/verify_witness_fractions.py 11 60619 witness_a11.txt
```

The order of the search depends on thread timing, so node counts, the shape of a ledger and the
particular witness differ from run to run; the answers (NONE / existence of a witness) do not.
The unfinished ledgers (`runs/n10/rr22795`, `runs/n10/rr22795w`, `runs/n11/rr60592`) are records of what
was searched: state, logs and the sub-problem definitions (`fix.tar.xz`) are in the repository, the
per-task working checkpoints (40–145 MB) are not, so continuing them means re-running their open
sub-problems from the fix files.

## 5. Remaining assumptions and open points

* **a(10) and a(11) are not determined.**  Open: N = 22795, 22796, 22797 (n = 10) and every
  candidate from 60592 up to the upper bound (n = 11).
* The bounds given at the start for smaller N (nothing below 22792 for n = 10 and below 60590 for
  n = 11) are covered by the root certificates `a101877/certificates/cert_n10_K22791.txt` and
  `cert_n11_K60589.txt` (written by the earlier solver `a101877_v2`).  They were re-checked on
  2026-12-06 with the independent `a101877/verify_bounds.py`, together with the witnesses at 22800
  and 60619 (output `a101877/runs/verify_bounds.txt`).  So 22792 ≤ a(10) ≤ 22800 and
  60590 ≤ a(11) ≤ 60619 rest on independently checked certificates and witnesses alone.  The
  sharper lower bounds 22795 and 60592 also need the exhaustive searches of this job, which have no
  independent certificate (next point).
* The infeasibility results are computer proofs.  They rest on the correctness of
  `a101877/fast/ef.cpp` and `core.h` (validated by the gates of §2, not formally verified), of the
  compiler and of the hardware (each proof was run once).  The witnesses rest on nothing but
  the verifier.
* **No conclusion can be drawn from the failed dives.**  For n = 7, 8, 9 a dive reaches the witness at
  a(n) within a few hundred nodes, and the dives at 22795, 22796 and 22797 backtrack heavily near
  the bottom of the tree — but so did the first dive at N = 60619 (2839 nodes, 680 dead ends, no
  witness), where a second dive with another configuration then found a witness.  Whether a(10)
  is 22795, 22796, 22797 or 22800 is open, and so is every candidate between 60592 and 60615
  for a(11).
* CPU accounting: a few chunks were stopped by hand before their `getrusage` record was written;
  their CPU time is entered in `runs/cpu_time.csv` as marked estimates.  Short development
  experiments run directly from the shell are not all recorded (estimated below 0.5 cpu-hours).

## 6. Resource usage

All times UTC; the container's local time zone is UTC, so local time = UTC.

| event | UTC |
|---|---|
| Job start (= Phase 1 start) | 2026-12-04T03:04:16Z |
| Phase 1 end = Phase 2 start (n = 10 start: first formal chunk for N = 22794) | 2026-12-04T05:34:46Z |
| n = 11 start (first run for N = 60590) | 2026-12-04T06:09:12Z |
| a(11) ≥ 60592 established (N = 60591 proven infeasible) | 2026-12-04T10:19:05Z |
| a(10) ≥ 22795 established (N = 22794 proven infeasible) | 2026-12-04T11:38:31Z |
| a(10) ≤ 22800 established (witness verified) | 2026-12-04T13:05:01Z |
| n = 11: witness at the bound known before, 60639, verified (gate 2) | 2026-12-04T14:59:25Z |
| a(11) ≤ 60630 established (witness verified) | 2026-12-04T15:27:03Z |
| a(11) ≤ 60619 established (witness verified) | 2026-12-04T16:56:13Z |
| End of the computations (Phase 2 end: n = 10 and n = 11 left with bounds) | 2026-12-04T16:56:24Z |
| Job end | 2026-12-04T16:59:32Z |

**Total elapsed wall time: 13 h 55 min 16 s** (job start to job end).  The job ran in one session without interruption, so the wall time excluding gaps between sessions is the same.

Wall time per phase:

| phase | from | to | wall time |
|---|---|---|---|
| Phase 1 (algorithms, gates, benchmarks) | 2026-12-04T03:04:16Z | 2026-12-04T05:34:46Z | 2 h 30 min 30 s |
| Phase 2, main effort on n = 10 (n = 11 interleaved) | 2026-12-04T05:34:46Z | 2026-12-04T13:37:00Z | 8 h 02 min 14 s |
| Phase 2, main effort on n = 11 (n = 10 probes interleaved) | 2026-12-04T13:37:00Z | 2026-12-04T16:56:24Z | 3 h 19 min 24 s |
| Final write-up and accounting | 2026-12-04T16:56:24Z | 2026-12-04T16:59:32Z | 0 h 03 min 08 s |

n = 10 and n = 11 were interleaved on the 4 cores (NOTES.md §5, §8), so the wall-clock split of Phase 2 follows where the main effort was; the CPU table below separates the two exactly by run.

### CPU time of the heavy computations

From `runs/cpu_time.csv` (one row per run: `getrusage` of the child process, written by `runs/timed.py` or by the driver; per solver call of the ledgers: `runs/n*/rr*/runs.csv`).

| computations | recorded runs | cpu seconds (user+sys) | cpu hours |
|---|---|---|---|
| Phase 1 (gates, benchmarks) | 4 | 893 | 0.25 |
| Phase 2, n = 10 | 61 | 80920 | 22.48 |
| Phase 2, n = 11 | 68 | 55878 | 15.52 |
| **total** | 133 | 137691 | **38.25** |

Of this, 1269 cpu-s are marked estimates for chunks that were stopped by hand before their record was written.  Machine: 4 cores.

### Tokens and estimated credit usage

From the session transcript (`runs/token_usage.py`, which reads the JSONL transcript(s) of this job under `~/.claude/projects/`, de-duplicated by message id).  The last API calls of the job (those after this file was written) cannot be included; `python3 runs/token_usage.py` gives the figure at any later time.

Token usage as of 2026-12-04T16:59:33Z (source: 1 transcript file(s) under ~/.claude/projects/, models: claude-fable-5-2)

| scope | API calls | input | output | cache write 5m | cache write 1h | cache read | estimated credit usage (USD) |
|---|---|---|---|---|---|---|---|
| TOTAL | 445 | 853 | 850,774 | 0 | 1,519,698 | 99,968,924 | 78.35 |
| Phase 1 (algorithms, gates, benchmarks) [2026-12-04T03:04:00Z .. 2026-12-04T05:34:46Z] | 127 | 245 | 418,935 | 0 | 780,436 | 25,490,405 | 34.34 |
| Phase 2, main effort on n = 10 (n = 11 interleaved) [2026-12-04T05:34:46Z .. 2026-12-04T13:37:00Z] | 244 | 468 | 352,069 | 0 | 620,188 | 56,322,273 | 35.27 |
| Phase 2, main effort on n = 11 (n = 10 probes interleaved) [2026-12-04T13:37:00Z .. 2026-12-04T16:56:24Z] | 66 | 125 | 68,726 | 0 | 105,537 | 15,755,480 | 7.59 |
| Final write-up and accounting [2026-12-04T16:56:24Z .. now] | 8 | 15 | 11,044 | 0 | 13,537 | 2,400,766 | 1.14 |

Prices used (claude-fable-5-2, USD per MTok): input 8.0, output 40.0, cache write 5m 10.0, cache write 1h 16.0, cache read 0.2; source https://platform.claude.com/docs/en/about-claude/pricing (retrieved 2026-12-04T05:10Z).
The cost column is an **estimate** (estimated credit usage); the authoritative figure is the account's usage/billing page.

**The cost figures are estimated credit usage, not a bill.  The authoritative figure is the account's usage / billing page.**
