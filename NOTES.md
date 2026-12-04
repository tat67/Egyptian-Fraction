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
