# NOTES — A101877, a(10) and a(11) (autonomous job started 2026-12-04T03:04:16Z)

This file records the decisions taken without asking, the design notes of every algorithm that is
used for a claim, and why each pruning rule is exact (no solution can be lost).

## 0. Reading of the task (decisions)

* a(n) = least N such that some S ⊆ {1..N} has Σ_{s∈S} 1/s = n.  For the least such N every witness
  contains N.  So the production run checks, for N = lower bound, lower bound + 1, …, the question
  **W(n, N): "is there S ⊆ {1..N} with N ∈ S and Σ 1/s = n?"** (mode `witness`).
  The first N with answer yes is a(n), provided that all smaller N are infeasible:
  values below the published lower bounds (22792 for n = 10, 60590 for n = 11) are taken from
  the earlier certified work in this repository (`a101877/certificates/`, re-checked by
  `a101877/verify_bounds.py`); every N from the lower bound up to a(n) − 1 is decided here.
* "Infeasible" for an N in the range means W(n, N) has no solution.  Since W(n, N') is false for all
  N' < N (by induction along the run), this is the same as "no subset of {1..N} sums to n".
* The repository branch is `claude/oeis-a101877-a10-a11-xa4887`; all new code lives in
  `a101877/fast/`, logs and accounting in `runs/` (top level).
* The container clock is UTC, so "local time" = UTC.
* Sources: OEIS A101877 (fetched, text saved in the scratchpad), hvds/seq `A101877/` (cloned; its
  C solver v9.7 is the one that wrongly reported "no solution" at k = 3230 for n = 8, see
  `a101877/hvds_check/`), Martin & Shi arXiv:2107.05076 (PDF read; their algorithm enumerates *all*
  representations prime power by prime power and took 56 h for n = 7, N = 1230 — it is the baseline
  idea, not usable at N ≈ 22800), and the earlier solver of this repository `a101877_v2.cpp`
  (Lagrangian branch and bound; baseline for the benchmarks).

## 1. Common exact framework (unchanged from a101877_v2, re-derived)

Fix the target r (= n) and K (= N).

1. **p-adic integrality.**  For a prime p ≤ K let p^E ≤ K < p^(E+1).  For x with p | x write
   x = p^v u, p ∤ u and c_p(x) = p^(E−v) u^(−1) mod p^E.  The p-part of the partial fraction
   expansion of 1/x is c_p(x)/p^E, hence for S ⊆ [1..K]:
   Σ_S 1/x is p-integral ⇔ res_p(S) := Σ_{x∈S, p|x} c_p(x) ≡ 0 (mod p^E).
   (For a rational target r = a/b the right-hand side is the p-part t_p of r; used only in tests.)
2. **Candidate set U.**  x is deleted when for some p | x no set of remaining multiples of p that
   contains x has res_p ≡ t_p; repeated to a fixed point.  Every solution S lies in U.
   In particular N ∉ U ⇒ W(n, N) is false (skip rule for N; this is the "N cannot appear in any
   representation" rule of the task, proved by the subset-sum reachability computation itself).
3. **Exclusion form.**  E = U \ S, Δ = Σ_U 1/x − r.  S is a solution ⇔ E is residue-fixing
   (res_p(E) ≡ R_p := res_p(U) − t_p for every p) and Σ_E 1/x = Δ.  For a residue-fixing E the
   number Σ_E 1/x − Δ has no prime in its denominator, so it is an integer.
   The solvers require 0 ≤ Δ < 1 (checked: otherwise they answer UNSUPPORTED); then a residue-fixing
   E with Σ_E 1/x < Δ + 1 is a solution.
4. **Fixed point costs.**  lo[x] = ⌊2^48/x⌋, hi[x] = ⌈2^48/x⌉, Dhi = Σ_U hi[x] − ⌊2^48 r⌋.
   Every solution E has cost(E) := Σ_{x∈E} lo[x] ≤ 2^48 Δ ≤ Dhi.  All bounds below are lower bounds
   on cost(E) over the solutions of a subproblem, compared with Dhi; nothing depends on rounding
   direction other than through these two inequalities.
5. **Blocks and the Lagrangian bound.**  One block per prime p with candidates: the multiples of p in
   U with the constraint res_p ≡ R_p.  Give every element x integer weights λ_p[x] (p | x) with
   Σ_p λ_p[x] = lo[x].  For a solution E:
   cost(E) = Σ_p Σ_{x∈E, p|x} λ_p[x] ≥ Σ_p min{ Σ_{x∈T} λ_p[x] : T ⊆ multiples of p, res_p(T) ≡ R_p }.
   The per-block minimum is computed exactly (dynamic program over residues, by valuation level).
   The inequality holds for *any* weights, so the quality of the subgradient optimisation affects
   only speed, never correctness.
6. **Reduced-cost ("regret") fixing.**  With block optima val_p and the block minima in_p(x), out_p(x)
   under "x forced into E" / "x forced out": if Σ_p val_p + Σ_{p|x} (in_p(x) − val_p) > Dhi no
   solution contains x in E, so x is fixed out; symmetric for fixed in.  (Each block's minimum over
   sets containing x is ≥ in_p(x); the other blocks are bounded by val_p.)
7. **Witness check.**  A reported S is re-checked inside the solver (all residues, enclosure of the
   sum in (r − 1, r + 1)) and independently by `verify_witness_fractions.py` (Python `Fraction`).

## 2. New algorithm: option-list branch and bound with dominance (`a101877/fast/ef.cpp`)

### 2.1 Observations that make it fast
At the Lagrangian optimum for N ≈ 22800 only a fraction of the 17218 candidates remains free after
regret fixing, and for every prime p ≳ 150 the number of residue-fixing subsets of the free multiples
of p whose block cost is within the gap G = Dhi − LB of the block optimum is small (≤ a few
thousand, mostly < 200); it explodes only for the "hub" primes.  Many of these subsets are
duplicates of each other in the strongest possible sense (e.g. {2p} versus {3p, 6p}: equal sum).

### 2.2 The canonical solution (basis of all dominance rules)
Let Sol be the set of all solutions E (excluded sets) of the original problem.  Order sets by the key
κ(E) = (−|E|, Σ_{x∈E} x) lexicographically and fix one solution **E\*** with minimal key (largest
|E|, then smallest sum of elements).  Every rule below is of one of two kinds:

* **N-rule (necessary condition):** it removes only sets that are not solutions of the current
  restricted problem; if E\* is still present before the rule it is present afterwards.
* **D-rule (dominance):** it removes only solutions E for which an explicit other solution E' of the
  *original* problem with κ(E') < κ(E) exists; such an E is not E\*.

By induction E\* is never removed, so "no solution found after exhaustive search" proves Sol = ∅.
A reported witness is always re-verified exactly, so D-rules cannot produce a wrong "FOUND" either.

The basic D-fact: let P, Q ⊆ U be disjoint, Q not containing N in witness mode, with
Σ_P 1/x = Σ_Q 1/x and (|Q| > |P| or (|Q| = |P| and Σ_Q x < Σ_P x)).  If a solution E satisfies
P ⊆ E and Q ∩ E = ∅ then E' = (E \ P) ∪ Q is a solution (same sum ⇒ same residues, E' ⊆ U, N ∉ E')
with κ(E') < κ(E).  Hence E\* satisfies the clause  ⋁_{x∈P} (x ∉ E) ∨ ⋁_{y∈Q} (y ∈ E).

### 2.3 Steps and why each is exact
* **Phase A** (full model): Lagrangian bound + regret fixing as in §1.5–1.6, repeated three times
  (N-rules).  Elements fixed in/out are compiled into the targets of a **compact model** on the F
  free elements; budget := Dhi − Σ_{x fixed in} lo[x].
* **R1 (bound, N).**  For a node (a set of element fixings and, for list blocks, a set of alive
  options): Σ_blocks min_b ≤ budget is necessary for a solution, where min_b is the minimum of the
  block cost over the alive options (list block) or over all residue-fixing subsets respecting the
  fixings (DP block).  Proof as in §1.5: the block-b part of a solution is one of the sets the
  minimum ranges over.
* **R2 (option lists, N).**  With weights λ and bound LB = Σ_b val_b, every solution E satisfies, for
  each block b, cost_b(E_b) ≤ budget − Σ_{b'≠b} val_{b'} = val_b + G.  So the list of *all* subsets
  T of the free multiples of p with res_p(T) ≡ target and cost_b(T) ≤ val_b + G contains the block-b
  part of every solution.  A block whose list has at most `listcap` entries becomes a *list block*
  (its feasible sets are restricted to the list from then on, which only strengthens the bound).
  The enumeration is a depth-first search over the free elements with exact "cheapest completion"
  tables over Z/p^E, so it is complete.
* **R3 (equal-sum classes, D).**  If two options o, o' of one list block have exactly equal
  reciprocal sums and κ(o') < κ(o) (more elements, or as many and a smaller element sum) then o
  is removed: apply the D-fact to P = o \ o', Q = o' \ o (every element of Q is a multiple of the
  block's prime(s) that is not in E when E_b = o; options never contain N).  o' need not survive later
  filters — the rule only uses that o' ⊆ U \ {N}.
  *Exact equality test.*  Sums are compared through their residues modulo four primes
  p₁..p₄ just below 2^61 (found by a deterministic Miller–Rabin test; all > N).  For the symmetric
  difference D = P ∪ Q put L = ∏_{x∈D} x and M = Σ_P L/x − Σ_Q L/x ∈ Z, |M| < |D|·N^{|D|}.
  Equal residues ⇔ m := p₁p₂p₃p₄ divides M (L is invertible mod m).  The rule is applied only if
  |D|·N^{|D|} < 2^243 < m, and then m | M forces M = 0, i.e. exact equality.  (For N < 2^17 this
  allows |D| ≤ 14; larger differences are simply not used.)
* **R4 (option regret filter, N).**  An alive option o of list block b is deleted if
  cost_b(o) − val_b + Σ_{b'≠b} max_{x∈o} (in_{b'}(x) − val_{b'}) > G.  Valid because, given E_b = o,
  block b costs cost_b(o) and every other block b' costs at least its minimum under any single
  forced element of o, in particular the largest of them.
* **R5 (propagation, N).**  If no alive option of a list block contains x, x is fixed out; if all alive
  options contain x, x is fixed in; a fixed element kills the options of other list blocks that
  disagree with it.
* **R6 (branching).**  A free element x is chosen; the children "x ∈ E" and "x ∉ E" partition the
  node's sets.
* **R7 (leaves).**  If the block optima agree on every free element, their union E is residue-fixing
  with cost = Σ_b val_b ≤ budget, hence (Δ < 1) a solution; it is re-verified exactly before it is
  reported.  A node is closed only by R1 (bound > budget, or some block has no feasible set) or by a
  violated clause (R9).
* **R8 (joins, N).**  Two list blocks a, b that share elements may be replaced by one list block
  whose options are all unions o_a ∪ o_b of options that agree on the shared elements and satisfy
  regret_a(o_a) + regret_b(o_b) ≤ G (at the current weights).  Every solution's parts in a and b are
  such a pair (agreement is necessary; the regret bound is R2 applied to the pair of blocks: the
  other blocks cost at least their optima).  The joined block's cost is the sum of the two costs.
* **R9 (dominance clauses, D).**  All relations with at most four terms are generated:
  1/a = 1/b + 1/c;  1/a = 1/b + 1/c + 1/d  (P = {a}, Q = right-hand side);
  1/a + 1/b = 1/c + 1/d with c + d < a + b  (P = {a, b}, Q = {c, d});
  restricted to P ⊆ {free or fixed in}, Q ⊆ {free or fixed out} \ {N}.  Candidates are found by
  hashing (residues mod p₁) and **each relation is verified by exact integer cross-multiplication
  in 128-bit arithmetic** before use (the hash only proposes; completeness of the list is not
  needed).  By the D-fact each gives a clause; literals that are false under the Phase-A fixings are
  dropped.  Clauses are used (i) for unit propagation in every node (a violated clause closes the
  node), (ii) to delete options of a list block that violate a clause all of whose elements lie in
  the block.
* **Root tightening loop.**  Repeat up to `rootrounds` times: subgradient optimisation and filtering
  (R1, R4, R5, regret fixing, R9) → pull back fixings and multipliers → new option lists for DP blocks
  whose list is now short enough (R2) → R9 option filter and R3 → joins (R8).  Each step is an N- or
  D-rule on the current problem.
* **Checkpoints.**  The root model (free set, fixings, blocks, lists, clauses) is saved once
  (`PREFIX.model`) and re-loaded by later calls, so every call works on identical lists; an open node
  is stored as its element-fixing vector (alive sets are recomputed from the fixings, a superset of
  what was alive, which is sound); a hash of the model is stored in the checkpoint and compared on
  resume.

### 2.4 Complexity and what limits it
Per Lagrangian pass: Σ over list blocks of (alive options × option size) + the DP blocks (≈ N
operations each), 0.3–0.6 ms on one core at N ≈ 22800 (v2: 17 ms per pass on the full model).
The size of the search tree is governed by the gap G in units of one element cost 1/N:
closing at the root or within a few hundred nodes for G ≲ 0.6 (N = 22792, 22793), but far out of
reach for G ≳ 1.7 (N = 22794: > 10^7 nodes estimated).  Diagnosis (runs with `diag=3,4,5`): the
LP relaxation behind the bound has a huge optimal face; at the optimum the small-prime hub blocks
carry weight ≈ 0 on almost all shared elements, i.e. residue conditions modulo small prime powers
(parity-like conditions on thousands of elements) are invisible to the relaxation, and fixing any
single element leaves the bound unchanged on one side.  Strong branching, joins, clause propagation
and the option-level reformulations that were tried or analysed do not change this (see §3).

## 3. Ideas evaluated and not used / not sufficient

* Pure prime-by-prime enumeration (Martin–Shi, hvds): the number of residual states is the number
  of distinct partial sums; near the Lagrangian optimum there are ~2^280 combinations of
  near-optimal choices for the primes in (150, 1000] alone, so plain enumeration is hopeless.
  The useful part of the idea (per-prime "menus", deduplication of equal residual contributions)
  is exactly what R2/R3 implement, with the menus restricted by the Lagrangian gap.
* Layered enumeration over the list blocks with fixed multipliers and merging of equal partial sums:
  measured at N = 22794 after root tightening — 78 of 219 list blocks have ≥ 2 options within 0.02
  element costs of their optimum, 5·10^32 combinations within total regret 0.1: not enumerable.
* Dense DP over the joint residue group Z/lcm(1..m) for the primes > N/(m+1): exact and cheap for
  m ≤ ~16, but after R3 those primes have a single option class at the relevant N.
* Fixed-multiplier depth-first enumeration with suffix tables (10^7 nodes/s): rejected after
  measuring the degeneracy of the Lagrangian optimum (hundreds of exactly tied options).
* Hub blocks that see the list blocks as multiple-choice groups (option-level instead of
  element-level coupling): analysed, not implemented — a single modular condition can still be met
  by correlating two fractional blocks, so the relaxation stays weak for the same reason.
* Strong branching (measured at the N = 22794 root on 240 random free elements, 40 subgradient
  iterations per child): for every candidate one child has gain 0.0000; no single-element branching
  is productive on both sides.
* CP-SAT / MILP cross-checks: not used; the independent cross-checks are the complete enumerator
  `a101877_dfs.cpp`, the brute force `tests/brute.py` and the differential tests (§4).

## 4. Validation gates (all logs under `runs/gates/`)

1. `tests/gates.sh`: a(1..9) reproduced — "prove n a(n)−1" answers NONE and "witness n a(n)" answers
   FOUND with a witness that passes `verify_witness_fractions.py`, for every n ≤ 9.
2. Witness at the published upper bounds (22820 for n = 10, 60639 for n = 11): see `runs/gates/g2_*`.
3. (a) `tests/crosscheck_dfs.py`: FOUND ⇔ (count > 0) against the complete enumeration of
   `a101877_dfs.cpp` for all K around a(n), n = 2..6 (277 pairs).
   (b) `tests/random_small.py`: random rational targets, K ≤ 34, against the independent
   meet-in-the-middle brute force `tests/brute.py` (667 instances).
   (c) `tests/differential.py`: targets n + s/q scanned across the feasibility threshold; default
   solver vs. solver without D-rules vs. plain Lagrangian branch and bound (N-rules only); the
   three must agree on every instance (> 4000 instances, both modes).
   A soundness bug introduced during development (stale DP marginals for elements fixed at the root)
   was caught by gate 1 (a(6) = 469 reported infeasible) and fixed before any result was recorded.

## 5. Decisions taken during the run (chronological)

* **Phase boundary.**  Phase 1 ended at 2026-12-04T05:34:46Z when the first formal Phase-2 chunk for
  N = 22794 started.  The two formal proof runs for N = 22792 and N = 22793 (run ids
  `n10_N22792_proof`, `n10_N22793_proof`, 05:07Z) were executed during the Phase-1 wrap-up with the
  gated binary and are booked under phase 2 in `runs/cpu_time.csv`.
* **Gate 2 for n = 11 (witness at 60639) is deferred, not passed yet.**  The first attempt (05:15Z)
  was killed by the 9-minute command limit while still in the model-building stage: at N ≈ 60600 with
  a root gap of 36 elements nothing can be fixed, the dominance-relation generation (hash join over
  ~10⁹ pairs) alone exceeds the limit and one search node costs > 1 s.  A second attempt with
  `nodom=1` reached the tree search after 262 s.  The witness search at 60639 is therefore run
  later with a resumable model and is reported for what it is.
* **Gap calibration** (`tests/gap_calibration.py`; n = 7: N = 1236..1262, n = 8: N = 3220..3250,
  n = 9: N = 8490..8501): in all three ranges every candidate N whose root gap is positive is
  feasible and every infeasible N is closed by the root bound.  For n = 10 the first candidates with a
  positive gap were infeasible (22792: gap 0.3, 22793: gap 0.54) and N = 22794 has gap 1.68 — about
  the gap of a(8) = 3228 (1.53).  Consequence for the plan: N = 22794 is attacked first and with most
  of the compute (it is both the next N in increasing order and a plausible value of a(10)).
* **Branching rules** 3/4/5 (largest prime factor first, …) and smaller iteration counts were compared
  from the same checkpoint of N = 22794 (120 s each): progress 2.9·10⁻³ (default rule) versus
  0.7·10⁻³, 1.7·10⁻³ and 0.4·10⁻³.  The default rule is kept.  (All rules are exact: any element
  may be branched on; the rule only changes the order.)
* **If an N cannot be decided** in the available time it is reported as *undecided* with its
  checkpoint, and the final answer is given as rigorous bounds
  (largest proven lower bound, smallest verified witness) rather than as a value.
* **Per-node effort (06:30–06:45Z).**  Experiments on fixed subtrees of the N = 22794 search
  (`only=i` experiment mode: the i-th deepest open node of a checkpoint is searched alone and nothing is
  written) showed that the default per-node effort (60 subgradient passes, 25 after each filter round,
  at most 4 filter rounds) was far too small in the low-gap regime: with 200/80/16 the same four
  subtrees need ≥ 4× fewer passes in total (e.g. 455 → 3 nodes for one of them), with 100/40/8 about
  3× fewer.  The production run of N = 22794 was switched to `nodeiters=100 reiters=40 rounds=8` (chunk
  006) and then `nodeiters=200 reiters=80 rounds=16` (chunk 007 on); its progress rate went from
  ≈ 1.4·10⁻⁵/s to ≈ 1.4·10⁻⁴/s.  These options only change how long the bound is optimised and how
  often the filters are repeated in a node; every bound/filter step is the same exact rule as before,
  and open nodes written by one setting are valid open nodes for any other setting (a checkpoint is a
  list of element-fixing vectors that partition the unexplored part of the tree).
* **Strong branching** (`sb=K sbit=I`, evaluate the K best candidates with I passes per child) was
  implemented and measured on the same subtrees: more total work than the default rule in all four
  settings tried; it stays off.
* **Incremental evaluation** (`incr=1`, now default): inside the subgradient loop only the blocks whose
  multipliers changed since the previous pass are re-evaluated; the others keep their value and optimal
  set.  The search trees are identical node for node (same node and pass counts on the test subtrees),
  the time per pass drops by ≈ 20 %.  The binary with this change was re-gated (`runs/gates/b2/`).
* **n = 11 is interleaved with n = 10** (06:09–06:27Z: N = 60590 and N = 60591) to have results for both
  n early; the runs are booked as phase `2-n11` in `runs/cpu_time.csv`.

## 6. Engine improvements made during Phase 2 (all exact; each re-gated before use)

The N = 22794 search showed that the time per subgradient pass and, above all, the quality of the
multipliers reached in each node decide whether a low-gap instance can be closed.  Three changes:

### 6.1 Incremental evaluation with a level-profile cache (`incr=2`, default)
Inside one call of the subgradient loop the fixings of the node are constant and a pass changes only
the multipliers of the elements on which the block optima currently disagree.
* Blocks none of whose multipliers changed keep their value and optimal set.
* For a DP block the level DP (core.h, `blockDP`) processes the elements level by level (p-adic
  valuation v descending); inside a level the order of the elements is irrelevant (the level-v
  transition of an element is a min-plus convolution with a two-point function on Z/p^v, and min-plus
  convolutions commute).  Elements whose multiplier has changed in a recent pass are called *volatile*.
  The cache built for a block ("rebuild") orders every level as (stable elements, volatile elements)
  and, when the level's state space is small compared with the number of its stable elements
  (S² ≤ n·(S+16), S = p^v), replaces the n stable elements by their *profile*
  P_v[r] = min cost of a subset of the level's stable elements with residue sum r — the min-plus
  convolution of the n two-point functions, computed by the same element recurrence started from the
  unit state.  A later pass in which only volatile multipliers changed restarts from the stored state
  in front of the first volatile position and applies each profile by one explicit min-plus
  convolution of size S.  By associativity/commutativity of min-plus convolution the value is the
  same block minimum as the full DP; the optimal set is recovered by backtracking through the stored
  tables (for a profile level: find r with pre[s−r] + P_v[r] = value, then the stored profile tables
  give the stable subset for r; it is re-marked only when r changes).  A multiplier change of a
  stable element marks it volatile and forces a rebuild; every call of the subgradient loop starts
  with a rebuild (fixings may have changed).
* Marginal passes (for the filters) always use the full DP.
* `incr=3` is a cross-check mode: every cached evaluation is compared with the full DP (value) and
  the cost of the returned set is recomputed; the per-element sums of the multipliers are checked
  after every loop.  It is part of the gates (`runs/gates/b4/differential_seed62_crosscheck.log`).
  With `incr=1`/`incr=2` versus `incr=0` the search trees are identical node for node.
  Speed: 2.25× faster than the full DP on the N = 22794 test subtrees.

### 6.2 Deflected subgradient (`cfm=1`, default in child nodes)
Direction d_t = g_t + β·d_{t−1} with β = max(0, −γ·⟨d_{t−1}, g_t⟩/‖d_{t−1}‖²), γ = 1.5
(Camerini–Fratta–Maffioli), Polyak step towards the target level, target = budget in child nodes
(`d0c=1`), halved after 60 passes without improvement (`stallc=60`).
*Exactness:* the bound Σ_b min_b(λ) is valid for **every** λ with Σ_b λ_b(x) = cost(x) for all x
(§1.5).  The direction has zero sum over the blocks of each element (g_t does, hence all d_t), but it is
a floating-point vector; therefore the integer increments are rounded per slot and then one slot of
each element is corrected so that the increments of the element sum to exactly 0.  The multipliers
are 64-bit integers; the invariant "sum over the blocks = cost" is asserted in `incr=3` mode.
*Effect:* at a depth-3 node of the N = 22794 tree the plain method reaches gap 1.6398 after 3200
passes, the deflected method 1.6276 after 400 and 1.5952 after 3200; total work on the test subtrees
drops by about 3×.

### 6.3 Per-node effort
Defaults raised to 200 passes, 80 after each filter round, at most 16 filter rounds per node
(§5).  Together with 6.1 and 6.2: N = 22793 closes in 22 nodes (before: 251).

### 6.4 Multiplier bound (overflow / sentinel safety) and a bug caught by the gates
*The bug.*  The first build of the deflected method (binary `ef_new3` of 07:50Z, never used for a
Phase-2 result) failed the differential gate: `tests/differential.py` seed 61 reported
`MISMATCH r=5 K=189 mode=prove: ['?', '?', 'Y']` and the direct run aborted with
"INTERNAL ERROR: profile backtracking failed".  Cause: in rare nodes the deflected directions
collapse (‖d‖ → 0 while ⟨d, g⟩ stays negative), the Polyak step (target − LB)/‖d‖² then grows
geometrically and drives single multipliers to ~10^18, i.e. past the "infinite" sentinel
`INF = 4·10^18` of the DPs.  The DP comparisons `v >= INF/2` then misclassify states.  Nothing wrong
was reported as a *result* (the internal consistency check aborted), but the build was discarded,
its gate logs were deleted, and the following guard was added before re-gating.

*The guard (exactness argument).*  All block minima are sums of at most one multiplier per element
of the block plus at most one sentinel.  Invariant enforced in every subgradient loop (phase A and
node loop): for every block b, Σ_{slots of b} |λ| ≤ `LAMSUM_LIMIT` = INF/4.  Under the invariant
every finite DP value lies in (−INF/4, INF/4); every value derived from an infeasible state is
≥ INF − INF/4 = 3/4·INF; so the test `v >= INF/2` separates the two cases exactly and no 64-bit sum
overflows (|values| < 5/4·INF < 2^63).  The loops maintain the per-block sums incrementally, stop as
soon as an update would violate the bound, and return the best multipliers seen (which satisfied the
bound when they were evaluated); the solver aborts if the bound is violated on entry.  The bound is
never active in the production instances (multipliers are ~10^13); it only makes the failure mode
impossible.
*Additional safeguards of the deflected method (heuristic quality only, no effect on validity):*
the direction is reset to the plain subgradient when ‖d‖² < ¼‖g‖², and the step is capped so that
no multiplier moves by more than 2·(budget − LB + 1) in one pass.

*Re-gating of the final engine* (binary "b4" = `ef` from 08:08Z on; logs in `runs/gates/b4/`):
gate 1 (a(1..9) incl. infeasibility of a(n)−1 and verified witnesses) PASSED; differential test
seed 61 (564 instances × 3 configurations, 0 mismatches); differential test seed 62 run entirely in
cross-check mode `incr=3` (362 instances, 0 mismatches, no internal check fired); random small
targets seed 7 (164 agree with brute force, 0 mismatches); cross-check against the complete DFS
enumeration (277 (n,K) pairs, 0 mismatches).

## 7. Re-rooting: the search as a tree of independent sub-problems (`runs/rr_driver.py`)

### 7.1 Observation (08:20Z)
The root of the search gets far more work than a node inside the tree: thousands of multiplier
passes, re-enumeration of every option list *within the current gap*, conversion of DP blocks into
list blocks, joins, dominance clauses, 12 tightening rounds.  Inside the tree the model is static.
Experiment on the open nodes of the N = 22794 checkpoint (depth 3, weight 1/8 each):

| open node | continued inside the tree | solved as a new root problem with the node's fixings |
|---|---|---|
| A | closes at once | closes at once (root bound) |
| B | 60 s: 3.5 % of the subtree done, 237 nodes (≈ 30 min extrapolated) | **closed completely in 111 cpu-s** (new root gap 0.89, free elements 7090 → 3581, 291 nodes) |
| C, D | – | new root gap 1.31 / 1.26, 24–27 % done after 100 s |

So a restart on a sub-problem is worth an order of magnitude.

### 7.2 Mechanism (solver options `fixfile=`, `dumpfix=`, `dumprel=`, `slimit=`)
* `dumpfix=DIR` writes every open node of a checkpoint as a *fix file*: one line `x v` for every
  candidate x that is fixed in that node (v = +1: x ∈ E, i.e. x is not in the set; v = −1: x ∉ E):
  the fixings of phase A, of the root model, the branching decisions on the path and everything
  derived from them by propagation, reduced-cost fixing and the dominance clauses.
  With `dumprel=R` only the open nodes of depth ≤ (minimal open depth) + R are written ("heavy"
  nodes); they are removed from the checkpoint, which books their weight as done; the deeper
  ("light") nodes stay and the same run is continued on them.
* `fixfile=F` starts the solver on the ordinary instance with the fixings of F imposed before
  phase A.  Everything else is the unchanged, gated root procedure (phase A, compact model, lists,
  joins, clauses, root rounds) followed by the usual search with its own model and checkpoint.
* `runs/rr_driver.py` keeps the ledger (`state.json`): task t0 is the ordinary search; when a task
  is not finished after its time slice (and its progress rate does not promise the end within
  3 more slices) its heavy open nodes become new tasks; tasks are processed depth-first, 4 at a
  time (one solver thread each: the root procedure is sequential, so this uses the 4 cores better
  than one 4-thread solver).

### 7.3 Why this is exact
1. *Cover.*  At any moment the solutions (more precisely: the canonical solution E*, §2.2) not yet
   excluded by a task lie in the subtree of one of its open nodes.  An open node is handed over
   either as a whole (its fix vector) or stays in the parent's checkpoint; `dumprel` removes a
   node from the checkpoint only after its fix file has been written, and the driver registers the
   new tasks before it deletes the backup of the parent's checkpoint (an interrupted dump is rolled
   back from the backup on restart).  The ledger check "moved weight = Σ weights of the children"
   is done for every split.
2. *Fixings are valid.*  Every fixing in a node's fix vector holds for E* if E* lies in that
   node's subtree (branching decisions define the subtree; the derived fixings were derived by the
   exact rules R1–R9 under those decisions).  Hence "E* lies in the subtree" implies "E* satisfies
   the fix file".
3. *Sub-problem.*  The solver started with `fixfile=F` decides exactly: "is there a canonical
   solution of the original instance that satisfies F?"  The rules it uses are either valid for
   every solution satisfying the fixings (Lagrangian bound, residue conditions, reduced-cost
   fixing) or valid for E* regardless of any fixings: the dominance clauses and the equal-sum
   canonicalisation only say "E* does not contain pattern P because exchanging P for P′ would give
   a better solution"; P′ is a set of candidates of the *original* instance with exactly the same
   reciprocal sum, so the exchange argument does not depend on F (a fixing can only remove options
   from a list; it never makes a removed option necessary).
4. Therefore: all tasks NONE ⇒ E* does not exist ⇒ no solution exists; and any FOUND comes with a
   set that is checked by exact arithmetic inside the solver and again by the independent verifier.
The time slices, the choice of heavy/light nodes, the number of passes etc. influence only the
running time.

### 7.4 Gate for the mechanism (`tests/split_test.py`, gate 3d)
Random targets around their feasibility threshold (both modes); every instance is solved directly
and by forced splitting: a deliberately weak run is stopped after 1–64 nodes, its open nodes are
dumped (all of them or only the heavy ones, then the parent is continued), every sub-problem is
solved with a random configuration or split again (recursion depth ≤ 2).  FOUND/NONE must agree
with the direct run; a lost node, a wrong sign or an invalid fixing turns a feasible instance into
NONE and is detected.  Logs: `runs/gates/b5/split_seed*.log`.

### 7.5 Relation cache (`relcache=FILE`, build "b6")
The dominance clauses (R9) come from the exchange relations 1/a = 1/c + 1/d, 1/a = 1/b + 1/c + 1/d and
1/a + 1/b = 1/c + 1/d (c + d < a + b) between candidates.  Without a cache they are searched among
the elements "possibly in E" (left side) and "possibly outside E" (right side) of the current
fixings, which costs 12–43 s per sub-problem for n = 10 (and minutes for n = 11).  With `relcache=`
the relations over **all** candidates (K excluded in mode witness) are computed once, stored, and each
sub-problem filters them by exactly the old condition (left side not fixed out, right side not fixed
in).  The set of relations, hence the clause set, is identical; every relation is still verified in
exact integer arithmetic when it is generated; the file carries K and a hash of the candidate set.
Check: sub-problems t44 and t11 give identical counts with and without the cache
(4/0/259 relations → 215 clauses, 552 literals; 78/3/25817 → 25679 clauses, 96014 literals).
Gate logs: `runs/gates/b6/` (gate 1; split test and differential test run through
`tests/ef_relcache.sh`, i.e. with the cache path).  Timeline, stated plainly: b6 went into the
driver at 09:27Z after gate 1 had passed and the split test had reached 735 sub-problems without a
mismatch; the remainder of the b6 gates was still running at that moment (result below in §7.6).

### 7.6 Gate results for builds b5 and b6 (the builds used by the driver)
* b5 (`fixfile`/`dumpfix`/`dumprel`/`slimit`/`nodelimit`; used for driver invocations 1–3):
  gate 1 PASSED; split test seed 11: 224 instances, 512 splits, 2031 sub-problems, 0 mismatches;
  differential seed 71: 152 instances × 3 configurations, 0 mismatches (`runs/gates/b5/`).
* b6 (= b5 + relation cache; used from invocation 4 on, 09:27Z):
  gate 1 PASSED (09:07Z); split test seed 21 through the cache path: 160 instances, 401 splits,
  1590 sub-problems, 0 mismatches (finished 09:37Z); differential seed 81 through the cache path:
  992 instances × 3 configurations, 0 mismatches (finished 09:48Z) (`runs/gates/b6/`).
  So the part of the b6 gates that was still running when b6 went into use also passed.

## 8. Phase 2 log of decisions (continued)

* **N = 22794 (n = 10) is infeasible** (11:38:31Z).  Proof = the in-tree search frozen after chunk 017
  (`runs/n10/N22794.log`, model and checkpoint archived in `runs/checkpoints/`, 160000 nodes, weight
  0.2245 closed) + the re-rooting ledger `runs/n10/rr22794/` (433 tasks, 810 solver calls, every task
  NONE; `runs/rr_verify.py` checks that the weights add up to 1; fix files in `fix.tar.xz` with
  SHA-256 list).  So a(10) ≥ 22795, and the "first candidate with a real root gap is feasible"
  pattern of n = 7, 8, 9 does **not** hold for n = 10 (gaps: 22792: 0.3, 22793: 0.54, 22794: 1.68,
  all infeasible).
* **N = 60591 (n = 11) is infeasible** (10:19:05Z; ledger `runs/n11/rr60591/`, 3 tasks; root gap 0.89).
  With N = 60590 (closed at the root) this gives a(11) ≥ 60592.  N = 60592 has root gap 2.09 with
  23630 free elements: a search of the size of N = 22794 or larger, at ≈ 3× the cost per pass.
* **Interleaving n = 10 and n = 11** (from 09:37Z): the n = 11 root models need long sequential
  preparation (phase A, relation cache ≈ 30 min), so n = 11 runs with 1–2 low-priority workers
  next to the n = 10 driver instead of waiting for n = 10 to end.  The order *inside* each n is
  strictly increasing N, as required.  Token usage "by phase" is split by time stamps and
  therefore attributes the interleaved period to n = 10 (stated in RESULT.md).
* **Driver policy benchmark** (recorded sub-problem t194 of the 22794 ledger, 2 workers):
  slice 60 s: 795 cpu-s (14 tasks); slice 20 s: 1186 cpu-s (41 tasks).  Short slices create too many
  sub-problems; 60 s is kept (results for other settings: benchmarks.md).
* **What the gap scaling means for N = 22795 and N = 60592** (decision, 11:45Z–12:20Z).  Measured
  cost of a complete proof: 22793 (root gap 0.54): seconds; 22794 (gap 1.68): 14.8 cpu-hours;
  60591 (gap 0.89): 0.68 cpu-h.  The 22794 ledger shows about one order of magnitude of work per
  +0.35–0.4 of gap.  N = 22795 has root gap 2.91 (sub-roots at re-rooting levels 1–4: ≈ 2.1, 1.9,
  1.9, 1.7) and N = 60592 has gap 2.09 with 23630 free elements at ≈ 3× the cost per pass.  An
  infeasibility proof for either one would take hundreds to thousands of cpu-hours on this
  4-core machine; it cannot be finished inside this job.  Only a *witness* can settle these N
  quickly.  Consequences:
  1. The searches at 22795 and 60592 are **time-boxed**.  They are complete searches that are
     stopped before the end, so their outcome is "undecided" unless a witness appears; nothing
     is claimed from them.
  2. After the time box, the remaining budget goes to **witness searches at the next candidates**
     (22796, 22797, 22800, 22802 for n = 10; candidates below 60639 for n = 11).  This deviates
     from "strictly increasing N" in the only way that still produces rigorous information: a
     witness at N' lowers the upper bound to N' (it cannot determine a(n) while a smaller
     candidate is undecided, and RESULT.md says so).  Reading of the task: the order rule exists
     so that the first feasible N is a(n); when an N cannot be decided, rigorous bounds are the
     deliverable ("or rigorous bounds if undetermined").
* **Driver order `order=dive`** (12:20Z).  The first invocation on 22795 used "newest task first",
  which spends the time in the least promising corner of the tree (deep sub-problems whose
  bound is closest to the budget).  For a witness the natural order is a global depth-first
  dive.  `order=dive` sorts open tasks by (re-rooting level + depth of the deepest open node +
  1), deepest first.  The order of tasks has no influence on exactness (the ledger is the same
  set of sub-problems, each solved exhaustively).
* **N = 60592 paused** at 11:41Z (ledger `runs/n11/rr60592/`: 63 tasks, 14 closed, weight 0.0373
  closed, 5691 cpu-s): undecided.  The cores go to the 22795 dive and to gate 2 for n = 11
  (witness at the published upper bound 60639, which had not been reproduced before; run ids
  `n11_N60639_run*`, option `nodom=1` as in the n = 10 witness dives: without dominance clauses
  the dive is not restricted to the canonical solution; a found set is verified exactly anyway).
* **Witness dive at N = 22803 with the current engine** (b6, 4 threads): found after 428 nodes
  (the Phase 1 engine needed 8548 nodes), the set is identical in size class and passes the
  verifier.  Rule of thumb from the dives at 22803/22816/22820: a dive succeeds almost without
  backtracking when the root gap is ≥ 10; the smallest gap with a known witness is 10.2 (22803).
  Whether witnesses exist at gaps 4.2–5.2 (22796, 22797, 22800, 22802) is exactly the open
  question.
* **Candidates for n = 11 in [60592, 60639]** (`dumpU 11 N`: N is a candidate iff it survives the
  prime-power filter as the largest element): 60592, 60593, 60598, 60599, 60600, 60602, 60604,
  60605, 60606, 60608, 60609, 60610, 60613, 60615, 60619, 60620, 60621, 60622, 60624, 60625,
  60627, 60628, 60629, 60630, 60632, 60634, 60635, 60636, 60639 (29 values).  All other N in
  the interval cannot be the largest element of a solution.
* **Driver order `order=probe nosplit=1`** (12:43Z).  After 35 minutes in dive order the 22795 search
  sat at re-rooting levels 12–15 (≈ 3700 free elements), closing sub-problem after sub-problem in the
  same deep corner, while about 20 open siblings per level at levels 1–9 had never been looked at.
  For a witness this is the wrong use of time: chronological backtracking only revisits the deepest
  decisions.  `order=probe` gives every open sub-problem one 60 s slice (a preferred dive into each
  sibling of the search path, shallowest first: a limited-discrepancy order) before any gets a
  second slice; `nosplit=1` keeps the tasks in-tree.  The ledger stays a complete cover of the
  instance; only the order of work changes, so nothing about exactness changes.  The driver also
  got a graceful stop (`touch DIR/STOP`).  Invocation 2 (dive order) was stopped by hand at 12:43Z;
  its CPU time is booked by `runs/cpu_reconcile.py`.
* **N = 22795: time box closed at 12:55:44Z, undecided.**  Ledger `runs/n10/rr22795/`: 301 sub-problems,
  75 closed, closed weight 0.0073, 7352 cpu-s (three invocations: newest-first, dive, probe).  The
  probes confirmed the low-gap picture: each sibling sub-problem at level 1 has root gap ≈ 2.0 and
  its preferred dive is cut by the bound at depth ≈ 20.  Observation that guides the rest of the
  job (from `tests/gap_calibration.py`, n = 7, 8, 9 and the n = 10 dives): **whenever a witness
  exists, the plain dive has found it within a few hundred nodes** (n = 7: 1243, gap 3.8, 27 nodes;
  n = 8: 3228, gap 1.5, 87 nodes; n = 9: 8498, gap 11.2, 102 nodes; n = 10: 22803, gap 10.2, 428
  nodes), while 22795 has resisted ≈ 10⁵ nodes.  This is evidence, not proof, that 22795 is
  infeasible; it stays "undecided".  The remaining candidates below 22803 get a plain dive each
  (one 9-minute chunk); a candidate that does not give a witness quickly is also left undecided.
* **Witness at N = 22800 (13:04Z) ⇒ a(10) ≤ 22800.**  The plain in-tree dive (default settings, 2
  threads, run `n10_N22800_run001`) found a set after 714 nodes (291 dead ends on the way, maximal
  depth 56).  `verify_witness_fractions.py 10 22800` → PASS (16332 elements).  The same chunk at
  22802 (997 nodes), 22797 (825) and 22796 (817) ended undecided.  With 22798 and 22799 not
  candidates, the possible values are now a(10) ∈ {22795, 22796, 22797, 22800}.
* **Witness-hunting configuration `nodom=1 nocanon=1`** (13:29Z).  The dominance clauses (R9) and
  the equal-sum canonicalisation (R3) remove every solution except the canonical one.  That is
  what a proof wants and exactly what a witness hunt does not want: a dive that is heading for
  a non-canonical solution is cut off although a solution lies ahead.  Calibration on N = 22800
  (2 threads): default 714 nodes / 491 cpu-s; `nodom=1 nocanon=1` 214 nodes / 150 cpu-s with only
  6 dead ends (the set found is a different one, 16362 elements, verifier PASS).  Both options
  only *switch pruning rules off*, so the search stays exhaustive and exact (a NONE in this
  configuration would also be a valid proof, just a much more expensive one); a FOUND is checked
  by the solver's exact integer test and by the independent verifier in any case.  All witness
  hunts from 13:30Z on use this configuration (files `runs/n10/N<N>w.*`, run ids `…_run101…`;
  for n = 11 the hunts below 60639 use it from the start).
* **Gate 2 for n = 11 (60639) paused at 13:37Z** after 12 chunks (8434 nodes, depth 2260, not a
  single dead end, no witness yet; checkpoint `runs/n11/N60639.*`).  At root gap 36 almost nothing
  is fixed by reduced costs, so the dive has to branch on thousands of elements one by one.  The
  cores go to a witness dive at N = 60600 (smooth candidate: 2³·3·5²·101; expected gap ≈ 5–6),
  which would be a *better* upper bound than the published one.  60639 is resumed when cores are
  free.
* **Witness at N = 60639 for n = 11 (14:59Z): gate 2 for n = 11 passed.**  Runs `n11_N60639_run001…013`
  (`nodom=1`, 4 threads): 9049 nodes, depth 2394, 167 dead ends only at the very end, 3.35 cpu-h;
  44432 elements; `verify_witness_fractions.py 11 60639` → PASS.  The published bound
  a(11) ≤ 60639 is reproduced with an explicit set (`witness_a11.txt`, until a smaller one is found).
* **A model for the root gap of a candidate** (used to choose the n = 11 candidates): the gap
  without the condition "N itself is in the set" grows by one unit for every new candidate
  (the new element can simply be excluded), plus jumps when a new multiple opens a cheaper
  option for some prime block; forcing N into the set costs almost nothing when N is smooth.
  Prediction for 60610 = 2·5·11·19·29 from gap(60600) = 5.2 and seven candidates in between:
  12.2; measured 12.15.
* **Threads in a witness dive.**  The in-tree search gives the shallowest open sibling to an idle
  thread, so t threads are t simultaneous dives (the preferred one and t − 1 from top-level
  siblings).  For a dive that succeeds without backtracking (60639: nodes/depth = 3.8 with 4
  threads) one thread reaches the witness in the same wall time with a quarter of the CPU.
  The n = 11 dives started after 15:00Z (60620, 60625, 60630; predicted gaps ≈ 16, 20, 24) use
  one thread each.
* **Witness at N = 60630 for n = 11 (15:26Z) ⇒ a(11) ≤ 60630** (the bound known before was 60639).
  Single-thread dive in the witness configuration, runs `n11_N60630_run001…003`: 792 nodes, no dead
  end at all, 1226 cpu-s, 44554 elements, verifier PASS.  Root gaps measured for n = 11 (witness
  configuration, after root tightening): 60600: 5.21, 60610: 12.15, 60613: 12.11, 60615: 12.92,
  60619: 25.81, 60620: 26.61, 60625: 29.49, 60630: 31.18, 60639: 36.34.  The jump between 60615
  and 60619 = 13·4663 is the 13th multiple of the prime 4663 becoming available.
  Dives at 60600 and 60610 (gaps 5.2 and 12.2) backtrack at the bottom and stay undecided; dives
  at 60619, 60620 and 60625 ran in parallel with 60630 (outcome: `runs/progress.log`, RESULT.md §1.2).
* **The witness configuration is a gated configuration**: it is configuration (B) of the
  differential gate 3b (`tests/differential.py`: default versus `nodom=1 nocanon=1` versus the
  plain search), which every production build passed with 0 mismatches.
* **Checkpoints in the repository.**  `runs/checkpoints/` holds the gzip-ed model and checkpoint
  of the in-tree part of the N = 22794 proof and of the small undecided dives.  Checkpoints of the
  long n = 11 dives are tens of megabytes (thousands of open nodes × 44000 bytes) and are not
  committed: no result rests on them, and a dive is reproduced by the command in RESULT.md §4.
  Ledger sub-problem definitions (fix files) are kept as `fix.tar.xz` + SHA-256 list for the
  complete ledgers; working models and checkpoints of ledgers are not committed (`runs/.gitignore`).
* **End of the computations.**  The remaining instances (22795, 22796, 22797 for n = 10; 60592 … for
  n = 11) are undecided.  A proof for the first of them is out of reach by three orders of
  magnitude with the present bound, and more undirected witness searching has a low and
  unquantifiable chance, so the job ends with rigorous bounds, as the task allows
  ("or rigorous bounds if undetermined").  What would be needed to finish: a stronger relaxation
  (the Lagrangian bound over single-prime blocks leaves an integrality gap of 2–5 elements at
  these N; joint blocks for pairs of large primes sharing elements are the natural next step), or
  ~10³–10⁴ cpu-hours with the present ledger mechanism, which parallelises trivially over
  sub-problems.
* **Witness at N = 60619 for n = 11 (16:56Z) ⇒ a(11) ≤ 60619.**  The first dive at 60619 (witness
  configuration, runs `n11_N60619_run001…008`) got stuck near the bottom (2839 nodes, 680 dead
  ends), as did the dives at 60620 and 60625.  A last round of fresh single-thread dives with other
  configurations (`branch=4`; `nodom=1` with canonicalisation on) was started at 16:24Z for
  60619 and 60620; the `nodom=1` dive at 60619 (run `n11_N60619_c_run001`) found a set after 1368
  nodes (44423 elements, verifier PASS).  The next smaller candidates (60615, 60613, 60610) have
  root gaps ≈ 12–13, where the dives get stuck, so the computations end here (16:56:24Z).
* **Correction of an earlier remark.**  The note of 12:55Z called the failed dives "evidence"
  that 22795 is infeasible.  The 60619 experience withdraws that: a dive that is stuck after
  hundreds of dead ends says nothing, because another configuration found a witness in the very
  same instance.  22795, 22796 and 22797 are simply undecided.
* **Final state.**  n = 10: 22792, 22793, 22794 infeasible (proofs), witness at 22800:
  22795 ≤ a(10) ≤ 22800.  n = 11: 60590, 60591 infeasible (proofs), witness at 60619:
  60592 ≤ a(11) ≤ 60619.
* **Unfinished ledgers in the repository.**  For `runs/n10/rr22795`, `runs/n10/rr22795w` and
  `runs/n11/rr60592` the repository holds `state.json`, the logs, `runs.csv` and the sub-problem
  definitions (`fix.tar.xz` + `fix.sha256`), not the per-task working models and checkpoints
  (40–145 MB per ledger).  They document the undecided searches; nothing is claimed from them
  (`runs/rr_verify.py` reports "LEDGER NOT COMPLETE" for each).
