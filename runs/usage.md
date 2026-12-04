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
- 2026-12-04T12:55:44Z: n = 10: N = 22795 time box closed, undecided (ledger runs/n10/rr22795: 301 sub-problems, 75 closed,
  7352 cpu-s; no witness).  A proof at root gap 2.91 is out of reach on 4 cores (NOTES.md §8).
- **2026-12-04T13:05:01Z: n = 10: witness at N = 22800 found (13:04:01Z) and verified  =>  a(10) <= 22800**,
  i.e. a(10) is one of 22795, 22796, 22797, 22800.
- 2026-12-04T13:30Z: witness-hunting configuration (nodom=1 nocanon=1) calibrated; dives at 22795, 22796, 22797.
- 2026-12-04T13:37Z: n = 11: gate-2 dive at 60639 paused (8434 nodes, no dead end); dives at 60600 (gap 5.2) and from
  14:10Z at 60610 (gap 12.2); 60639 resumed at 14:50Z.
- **2026-12-04T14:59:25Z: n = 11: witness at N = 60639 found (14:59:05Z) and verified** (gate 2 for n = 11; reproduces the
  published upper bound a(11) <= 60639; 13 chunks, 9049 nodes, 3.35 cpu-hours).
- **2026-12-04T15:27:03Z: n = 11: witness at N = 60630 found (15:26:16Z) and verified  =>  a(11) <= 60630** (new upper bound).
- **2026-12-04T16:56:13Z: n = 11: witness at N = 60619 found (16:56:04Z) and verified  =>  a(11) <= 60619.**
- **2026-12-04T16:56:24Z: end of the computations (Phase 2 end).**  n = 10: 22795 <= a(10) <= 22800 (22795, 22796, 22797
  undecided).  n = 11: 60592 <= a(11) <= 60619 (60592 ... 60615 undecided).  Neither value determined exactly.

## Job end
- UTC:   2026-12-04T16:59:32Z
- Local: Fri Dec  4 16:59:32 UTC 2026 (container local time zone is UTC)
- **Total elapsed wall time: 13 h 55 min 16 s** (job start 2026-12-04T03:04:16Z to job end).  One session, no restart:
  the wall time excluding gaps between sessions is the same.
- Phase 1: 03:04:16Z–05:34:46Z (2 h 30 min 30 s).  Phase 2: 05:34:46Z–16:56:24Z (11 h 21 min 38 s; n = 10 start 05:34:46Z,
  n = 11 start 06:09:12Z, both interleaved until the end of the computations at 16:56:24Z).  Final write-up: 16:56:24Z–job end.
- a(10) and a(11) were **not determined**; bounds established: a(11) >= 60592 at 10:19:05Z, a(10) >= 22795 at 11:38:31Z,
  a(10) <= 22800 at 13:05:01Z, a(11) <= 60630 at 15:27:03Z, a(11) <= 60619 at 16:56:13Z.
- Final result: 22795 <= a(10) <= 22800 and 60592 <= a(11) <= 60619 (RESULT.md).

## Token usage (refreshed at every milestone)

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

## CPU time of the heavy computations (from runs/cpu_time.csv, getrusage of each run)

As of 2026-12-04T16:59:33Z; 133 recorded runs.

| phase label | runs | wall seconds | cpu seconds (user+sys) | cpu hours |
|---|---|---|---|---|
| 1 | 4 | 524 | 893 | 0.25 |
| 2 | 61 | 40703 | 80920 | 22.48 |
| 2-n11 | 68 | 44967 | 55878 | 15.52 |
| TOTAL | 133 | 86194 | 137691 | 38.25 |

Phase labels: 1 = Phase 1 (gates, benchmarks), 2 = Phase 2 n = 10, 2-n11 = Phase 2 n = 11.  Short development
experiments (a few seconds to minutes each, run directly from the shell) are not all in the csv; see RESULT.md.
