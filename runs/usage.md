# Usage / accounting

## Job start
- UTC:   2026-12-04T03:04:16Z
- Local: Fri Dec  4 03:04:16 UTC 2026 (container local time zone is UTC)

## Sessions
- Session 1 start: 2026-12-04T03:04:16Z
- Phase 1 start: 2026-12-04T03:04:16Z (design + benchmarking of faster exact algorithms)
- Checkpoint 2026-12-04T03:34Z: sources read (OEIS, hvds/seq, Martin-Shi, repo v2 solver); root solver
  re-implemented (14x faster passes); data on LP degeneracy collected; designing option-list search.
- 2026-12-04T05:09:30Z checkpoint: Phase 1 gates passing on the new solver (`a101877/fast/ef.cpp`):
  gate 1 (a(1..9) incl. a(n)-1 infeasible) PASSED; brute force on random small targets: 667 instances, 0 mismatches;
  complete-enumeration cross-check n<=6: 277 pairs, 0 mismatches; differential tests: 4202 instances, 0 mismatches.
  New results so far: W(10,22792) and W(10,22793) infeasible (exact searches, 17 s and 24 s);
  witnesses found and verified at N = 22816 and N = 22803  =>  22794 <= a(10) <= 22803.
- **Phase 1 end / Phase 2 (n = 10) start: 2026-12-04T05:34:46Z** (Phase 1 wall time 2 h 30 min 30 s).
  Gates: 1 PASSED, 2 PASSED for n = 10 (witness at 22820 found by the new solver and verified;
  n = 11 at 60639 deferred, see NOTES.md §5), 3a/3b/3c PASSED (0 mismatches).
- 2026-12-04T06:14Z: n = 11: N = 60590 proven infeasible (a(11) >= 60591); N = 60591 undecided so far.
- 2026-12-04T08:08Z milestone: engine improvements gated and in production (per-node effort, level-profile DP cache,
  deflected subgradient, multiplier-bound guard; NOTES.md §6).  N = 22794 in-tree search: done fraction 0.2245 after
  17 chunks (160000 nodes, 7.35 cpu-hours).
- 2026-12-04T08:41Z milestone: re-rooting driver (NOTES.md §7) started on the 42 open nodes of N = 22794.
- 2026-12-04T10:19:05Z: n = 11: N = 60591 proven infeasible (ledger runs/n11/rr60591, 3 tasks)  =>  a(11) >= 60592.
- **2026-12-04T11:38:31Z: n = 10: N = 22794 proven infeasible** (17 in-tree chunks + ledger runs/n10/rr22794 with 433
  tasks; 7.35 + 7.41 cpu-hours)  =>  a(10) >= 22795.  N = 22795 started at 11:38:50Z.

## Token usage (refreshed at every milestone)

Token usage as of 2026-12-04T14:29:57Z (source: 1 transcript file(s) under ~/.claude/projects/, models: claude-fable-5-2)

| scope | API calls | input | output | cache write 5m | cache write 1h | cache read | estimated credit usage (USD) |
|---|---|---|---|---|---|---|---|
| TOTAL | 388 | 745 | 787,128 | 0 | 1,425,495 | 85,217,941 | 71.34 |
| Phase 1 (algorithms, gates, benchmarks) [2026-12-04T03:04:00Z .. 2026-12-04T05:34:46Z] | 127 | 245 | 418,935 | 0 | 780,436 | 25,490,405 | 34.34 |
| Phase 2, n = 10 [2026-12-04T05:34:46Z .. now] | 261 | 500 | 368,193 | 0 | 645,059 | 59,727,536 | 37.00 |

Prices used (claude-fable-5-2, USD per MTok): input 8.0, output 40.0, cache write 5m 10.0, cache write 1h 16.0, cache read 0.2; source https://platform.claude.com/docs/en/about-claude/pricing (retrieved 2026-12-04T05:10Z).
The cost column is an **estimate** (estimated credit usage); the authoritative figure is the account's usage/billing page.

## CPU time of the heavy computations (from runs/cpu_time.csv, getrusage of each run)

As of 2026-12-04T14:29:57Z; 88 recorded runs.

| phase label | runs | wall seconds | cpu seconds (user+sys) | cpu hours |
|---|---|---|---|---|
| 1 | 4 | 524 | 893 | 0.25 |
| 2 | 59 | 34912 | 73686 | 20.47 |
| 2-n11 | 25 | 17110 | 26674 | 7.41 |
| TOTAL | 88 | 52545 | 101254 | 28.13 |

Phase labels: 1 = Phase 1 (gates, benchmarks), 2 = Phase 2 n = 10, 2-n11 = Phase 2 n = 11.  Short development
experiments (a few seconds to minutes each, run directly from the shell) are not all in the csv; see RESULT.md.
