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

## Token usage (refreshed at every milestone)

Token usage as of 2026-12-04T05:55:13Z (source: 1 transcript file(s) under ~/.claude/projects/, models: claude-fable-5-2)

| scope | API calls | input | output | cache write 5m | cache write 1h | cache read | estimated credit usage (USD) |
|---|---|---|---|---|---|---|---|
| TOTAL | 133 | 256 | 425,838 | 0 | 789,855 | 26,557,429 | 34.98 |
| Phase 1 (algorithms, gates, benchmarks) [2026-12-04T03:04:00Z .. 2026-12-04T05:34:46Z] | 127 | 245 | 418,935 | 0 | 780,436 | 25,490,405 | 34.34 |
| Phase 2, n = 10 [2026-12-04T05:34:46Z .. now] | 6 | 11 | 6,903 | 0 | 9,419 | 1,067,024 | 0.64 |

Prices used (claude-fable-5-2, USD per MTok): input 8.0, output 40.0, cache write 5m 10.0, cache write 1h 16.0, cache read 0.2; source https://platform.claude.com/docs/en/about-claude/pricing (retrieved 2026-12-04T05:10Z).
The cost column is an **estimate** (estimated credit usage); the authoritative figure is the account's usage/billing page.
