# NOTES — autonomous job (started 2026-12-03 08:15 UTC)

Working log + design notes + proofs. Newest decisions are appended; nothing is deleted.

## 0. Reading of the task (ambiguities resolved)

* "Elements >= 2", antichain under divisibility, sum of reciprocals exactly 1. `T = {1}` is excluded by the statement.
* "n" below = |T|. `K` = the size being tested, `L = 1140` the split point between *main* elements (<= L) and
  *large* elements (> L); `J` = number of large elements.
* Order of work: Phase 1 (fast exact engine + gates + benchmarks), then close K = 42, then the lower bound (K <= 41),
  then the complete enumeration at the minimum size.

## 1. Basic lemmas (re-audit; each is used by the programs)

**L1 (no prime powers).** If `p^k in T` (k >= 1) then no other element is divisible by `p^k` (antichain), so every other
term `1/t` has `v_p(1/t) > -k` and `v_p(sum) = -k < 0`; the sum is not an integer. Hence every element has >= 2 distinct
prime factors.

**L2 (local criterion).** `sum_{t in T} 1/t` is an integer iff for every prime p the p-adic valuation of
`sum_{t in T, p | t} 1/t` is >= 0. (Terms not divisible by p are p-integral.) If moreover `0 < sum < 2`, the sum is 1.

**L3 (polar state).** For a prime q let `E_q = max v_q(t)` over the universe. For `t = q^v m` (q not dividing m),
`1/t = (m^{-1} mod q^v)/q^v (mod Z_(q))`. The program keeps `s_q = sum (m^{-1} mod q^v) q^{E_q - v} (mod q^{E_q})`
over the chosen elements divisible by q; `v_q(sum) >= 0` iff `s_q = 0`.

**L4 (order of decisions).** Elements are grouped by their largest prime factor P(t) ("block p"). After all blocks
with prime >= p are decided, every element divisible by p is decided, so `s_p` is final.


## 2. The new engine `padic_search.cpp` (design notes; why every rule is exact)

Problem solved by the program: given `L, K, J in {0,1}`, a target `a/b` (default 1) and the universe
`E = {t <= L : omega(t) >= 2}` (`--semi`: squarefree semiprimes only), list **all** pairs `(M, n)`:

    M subset of E, antichain, |M| = k := K - J;
    J = 0:  sum_M 1/t = a/b;
    J = 1:  n > L integer, no element of M divides n,  sum_M 1/t + 1/n = a/b.

(For J = 1 nothing is assumed about `n`; its shape is *derived*, 2.3.) Integer arithmetic only: values are kept in
fixed point with unit `2^-60`, `up(t) = ceil(2^60/t)`, `dn(t) = floor(2^60/t)`; every comparison used for pruning
rounds in the safe direction. A reported set is accepted only if all local conditions hold (then the sum differs from
the target by an integer) and the fixed-point window shows that this integer is 0 (2.3). For target 1 every reported
solution is additionally re-verified by `verify_antichain.py` and `verify_antichain.cpp`.

Expected complexity: no closed formula; the measured tree sizes are in section 3/4 and `runs/benchmarks.md`.

### 2.1 Order of decisions (generalises L4)

The primes `<= L/2` get a *rank* (any bijection onto `0..np-1`; default: rank = index, i.e. increasing; `--first LO HI`
puts the primes of `[LO, HI]` on top). The *block* of an element is its highest-ranked prime, its *fiber* is the pair
(highest, second-highest ranked prime). Elements are sorted by (block descending, fiber, value) and the DFS chooses the
elements of `M` in this order ("next chosen element" loop, conflict bitsets `comp` for the antichain condition).
Every element divisible by a prime `q` lies in a block of rank `>= rank(q)`. Hence, when the DFS position has passed
all blocks of rank `>= r`, the state `s_q` (L3; initialised with the polar part of `-a/b`) is **final** for every
`q` with `rank(q) >= r`. Any rank order is valid; it only changes the shape of the tree.

### 2.2 J = 0

A final state must be 0 (L2). A node is cut as soon as a finalised prime has `s_q != 0`.

### 2.3 J = 1: the shape of `n` is forced

Let `(M, n)` be a solution, `s_q` the final state of `M` (target included), `q` a prime, `q^e || n`.
`1/n = (m'^{-1} mod q^e)/q^e (mod Z_(q))` with `m' = n/q^e`. The q-adic polar parts must cancel, so

* `q` does not divide `n`  <=>  `s_q = 0`;
* if `e >= 1`: `s_q = u q^{E_q - e}` with `u` a unit, so **`e = E_q - v_q(s_q)`** (in particular `e <= E_q` and `q` is
  a prime of the table: some element of `M` is divisible by `q^e`), and **`u * (n/q^e) = -1 (mod q^e)`**.

Conversely, if these conditions hold for all primes, `sum_M 1/t + 1/n - a/b` is an integer. So `n` is determined by
`M`: `n = prod_{s_q != 0} q^{E_q - v_q(s_q)}`, and `(M, n)` is a solution iff every congruence holds, `n > L`, no
element of `M` divides `n`, and the integer is 0. (`n` is then not a prime power: `q^e <= L` for `e <= E_q`.)

*Integer = 0.* Let `cu = sum up(t)`, `cdn = sum dn(t)` over `M` (`cu - cdn <= k <= 62`), `T_dn <= 2^60 a/b <= T_up`.
The program accepts only if `cu + ceil(2^60/n) + 128 >= T_dn` and `cdn <= T_up + 128`; then
`|sum_M 1/t + 1/n - a/b| < 1/n + 2^-52 < 1`, so the integer is 0. During the search a branch is cut by value only if
`cu + (upper bound of the rest) < T_dn - ceil(2^60/n_min)` (`n_min` = a lower bound for `n` valid in the branch) or
`cdn + (lower bound of the rest) > T_up`; a solution violates neither.

### 2.4 "U-mode" (no candidate list yet)

When a prime `q` becomes final with `s_q != 0`, it joins `U` with the exponent `e_q` of 2.3 and `n_cur *= q^{e_q}`
(`n_cur | n`). Cuts: (a) a chosen element all of whose prime powers divide `n_cur` would divide `n`;
(b) value with `n_min = max(n_cur, L+1)`.

### 2.5 Candidate lists ("materialisation"), meet in the middle, sorted lists

At a block boundary, let all primes of rank `>= b0` be final. Every solution below the node has `n = n_cur * m`,
`m = prod q^{f_q}` over primes of rank `< b0`, `0 <= f_q <= mx_q`, where `mx_q = E_q` reduced to `v_q(t) - 1` whenever
a chosen element `t` has `q` as its only non-final prime and all other prime powers of `t` divide `n_cur` (else `t | n`).
For `q in U` the congruence of 2.3 reads `m = rho_q := -(u_q n_cur/q^{e_q})^{-1} (mod q^{e_q})`.
The program lists **all** such `m` (*candidates*): the non-final primes are split into two sides, each side enumerates
its products with their residues modulo the first (at most 4) moduli of `U`, the two sides are joined on
`r_A r_B = rho`, and the remaining moduli, `n > L`, independence against all chosen elements and the loss test 2.7 are
checked per joined candidate. Enumeration is pruned only by 2.7 (per-prime lower bounds of the loss). If a side or the
list exceeds its cap, or the estimated list is long (`> CMAX * n_cur`), **nothing is pruned** and the node stays in
U-mode; the attempt is repeated when `n_cur` has changed or three more blocks are final. At a leaf all primes are
final, the list is `{n_cur}` or empty, and materialisation is forced.

After that ("list mode") a prime `q` that becomes final filters the list: `s_q = 0` keeps the candidates not divisible
by `q`; `s_q != 0` keeps those with `v_q(n) = E_q - v_q(s_q)` satisfying the congruence, independence (for the elements
chosen since the last check) and 2.7. An empty list cuts the node; `n_min` = smallest candidate.
*Sorted lists:* a candidate carries the key (exponents in processing order, most significant first) and lists are
sorted by key, descending. All candidates of a list agree on every final prime, hence their exponents at the next prime
are non-increasing along the list and each filter step starts with a binary search (range cut); only the candidates
with the right exponent are examined individually.
*Residue need tables:* for lists of at most 8 candidates, `needTab[pos][r]` = least number of elements of the current
block at positions `>= pos` whose deltas add up to `r` (antichain ignored: a lower bound); if for every candidate the
residue still missing at the block prime needs more than the remaining number of elements, the node is cut.

### 2.6 Value bounds

*Fiber tables.* The fibers partition the universe, and the restriction of an antichain to a fiber is an antichain.
`g_f(i, c)` = max of `sum up` over `c`-element antichains of fiber `f` using positions `>= i` (exact enumeration; if a
fiber had more than 62 elements or 2*10^7 enumeration steps, the sum of the `c` largest values is used instead, still an
upper bound). `ubSuf[pos][c]` = knapsack maximum over the fibers behind `pos`: an upper bound for the sum of any
`c`-antichain inside positions `>= pos`. `minSuf[pos][c]` = sum of the `c` smallest `dn` behind `pos`.
*Root pruning.* `t` is removed from the universe if `up(t) + ub_{k-1}({x : x, t incomparable}) < T_dn - J ceil(2^60/(L+1))`,
iterated to a fixed point. No element of a solution is ever removed (induction on the removal steps: while all of `M`
is present, `M \ {t}` is a `(k-1)`-antichain inside the elements incomparable with `t`).
*Shapes with J >= 2* are only bounded: the program prints `ub_{K-J}(E) + J ceil(2^60/(L+1)) - T_dn`; if negative, the
shape is impossible ("VALUE BOUND: impossible").

### 2.7 Residue-aware loss bound (Lagrangian relaxation of the cardinality constraint)

Fix `lambda > 0` (the program takes `lambda = ubSuf[0][k] - ubSuf[0][k-1]`; the proof needs nothing about it).
`sur(t) = max(up(t) - lambda, 0)` ("surplus"), `def(t) = max(lambda - up(t), 0)` ("deficit"); for every finite set
`sum_S up = lambda |S| + sum_S sur - sum_S def`.

Let `i0 = LIDX` be the least prime index with (A1) `p_i p_{i+1} p_{i+2} > L`, (A2) `ceil(2^60/(p_i p_{i+1})) < lambda`,
(A3) every prime of index `< i` has smaller rank than every prime of index `>= i` (if there is none, the bound is
switched off). Call the primes of index `>= i0` *big*. By (A1) no element has three big primes; by (A2) an element with
two big primes is a deficit element; so a surplus element has at most one big prime `q`, and by (A3) it lies in block
`q` (the program re-checks this and aborts otherwise).

For a big prime `q` let `P_q` = surplus elements divisible by `q` (all in block `q`), `D_q` = deficit elements
divisible by `q`, `SURmax_q` = sum over the fibers of block `q` of the largest surplus of an antichain inside the fiber,
`w_t = 1/2` if `t` has two big primes, else 1. For a residue `R mod q^{E_q}`

    L_q[R] = min { SURmax_q - sum_A sur + sum_D w_t def(t) :  A subset P_q antichain, D subset D_q,
                                                             sum_{A u D} delta_q(t) = R }        (infinity if none)

(all antichain subsets of `P_q` are enumerated, then a 0/1 knapsack over `D_q`; halves are rounded down).

**Claim.** Let `idx` be a position, `rc` the rank of its block, `F` an antichain inside the positions `>= idx`, and for
every big prime `q` of rank `< rc` let `R_q = sum_{t in F} delta_q(t)`. Then

    sum_F up  <=  lambda |F| + surSuf[idx] - sum_{q big, rank(q) < rc} L_q[R_q],

where `surSuf[idx]` = sum over all fibers of the largest surplus of an antichain inside the fiber and behind `idx`.
If `idx` is the first position of its block, the same holds with `rank(q) <= rc`.

*Proof.* `sum_F up = lambda|F| + SUR(F) - DEF(F)`. For a big `q` of rank `< rc` put `A_q = F cap P_q`,
`D'_q = F cap D_q`. Block `q` lies entirely behind `idx`, so per fiber of block `q` the surplus of `F` is at most the
fiber maximum, and `SUR(F cap block q) = SUR(A_q) = SURmax_q - (SURmax_q - SUR(A_q))` with a non-negative bracket; in
all other fibers the surplus of `F` is at most the fiber maximum behind `idx`. So
`SUR(F) <= surSuf[idx] - sum_q (SURmax_q - SUR(A_q))`. Every deficit element is counted in at most two `D'_q`, with
weight 1/2 each if in two: `DEF(F) >= sum_q sum_{D'_q} w_t def(t)`. Finally the elements of `F` divisible by `q` are
exactly `A_q u D'_q`, so `(A_q, D'_q)` is admissible for `L_q[R_q]` and
`SURmax_q - SUR(A_q) + sum_{D'_q} w def >= L_q[R_q]`. The variant: if `idx` starts block `rc`, that block is entirely
behind `idx` as well. []

**Use.** At a node (chosen sum `cu`, `kleft` elements missing, next position `idx`) a solution below it has
`cu + sum_F up >= T_dn - ceil(2^60/n)`. If the final state of `q` has to be `req_q(n)` (2.3; 0 if `q` does not divide
`n`), then `R_q = req_q(n) - s_q`. Hence a candidate `n` is impossible below the node if

    sum_{q big, not final} L_q[req_q(n) - s_q]  >  cu + lambda kleft + surSuf[idx] - T_dn + ceil(2^60/n).

This test is applied to every candidate at materialisation, at every filter step and at node entry for short lists.
Inside the enumeration of the sides the exact residue is not known yet; there the per-prime lower bounds
"`q` not in `n`: `L_q[-s_q]`" and "`q^e || n`: `min_f L_q[f - s_q]` over the states `f` of valuation `E_q - e`" are
used (a part is dropped when its partial sum already exceeds the budget). For `J = 0` the single candidate is
"`n = 1`" (all primes out); with `K = 42`, `L = 1140` this test cuts the **root** (case (b), section 4).

Both rules only remove candidates/nodes that provably contain no solution.

### 2.8 Adaptive tasks, checkpoints

A *task* is a prefix `p = (i_1 < ... < i_j)` of positions: "the first `j` chosen elements are exactly `p`". The children
of `p` (`j < k`) are `p + (i)` for `i > i_j` not comparable with an element of `p` and with `i + (k - j) <= N`; the
solutions of `p` are the disjoint union of the solutions of its children (the `(j+1)`-st element is unique). The run
starts with the empty prefix; a task that exceeds its budget (`--budget` seconds, or `--budgetnodes`) is abandoned
(its solutions are discarded) and replaced by its children. `PREFIX.done` records `D p` (done) and `S p` (split) lines,
solutions go to `PREFIX.sol` before the `D` line is written; a restart rebuilds the task tree and continues.
`--time` stops a run cleanly (unfinished tasks stay pending). `complete=1` in the `RESULT` line means that no task is
pending, i.e. the whole search tree has been covered.

### 2.9 What made case (a) fast (history of the design)

1. Exact mode + U-mode with value bounds only: far too many nodes for 41+1.
2. Candidate lists by meet in the middle: lists were consistent with the congruences but huge.
3. Residue-aware loss bound 2.7: for the target 1 almost every `n` is impossible because its required residues are too
   expensive (a sample of random `n`: only ~2*10^-4 of the `n` without a prime > 67 survive at the root, none of 10^6
   sampled `n` with primes > 67).
4. Balanced sides (cost-carrying primes on both sides, join sorted by loss) and finer estimates.
5. Processing order: with the large primes first (default) a large prime in `U` immediately gives a list, and all lists
   die. Total for K = 42, J = 1: 230,116 nodes, 211,896 materialisations, 2,010 candidates, 264 s on 4 threads.

### 2.10 Root list (`--rootlist`, J = 1): all `n` that pass the loss test at the root

*Why.* For K = 43 the slack is larger (root budget 0.0314 instead of 0.0244) and the M-first search of 2.4/2.5 no longer
dies quickly: with one or two large primes in `U` the candidate list is too long to be written down, and every node with
three primes in `U` needs a meet-in-the-middle of about 1.5 million parts (1 s) that returns nothing. Measured
(`runs/k43_J1_umode.log`): 9 ppm of the tree in 520 s on 4 threads. A sample showed, however, that only about 10^5..10^6
integers `n` pass the *exact* loss test at the root. So the list is built once, at the root, and the DFS runs in list mode
from the first node.

*Statement.* Let `bS = LAM k + surSuf[0] - T_dn`. The root list is

    V = { n = prod_q q^{e_q} :  0 <= e_q <= E_q (primes of the table),  n > L,
          sum_{q big} L_q[req_q(n) - s0_q]  <=  bS + ceil(2^60 / max(n, L+1)) }

(`req_q(n)` = the final state forced by `n`, 2.3; `req_q = 0` if `q` does not divide `n`; `s0` = initial state).
**Every solution `(M, n)` has `n in V`:** by 2.3 `n` is a product of table primes with `e_q <= E_q`; apply the Claim of
2.7 with `idx = 0` (the variant "rank(q) <= rc": all big primes) and `F = M`: `R_q = req_q(n) - s0_q`, and
`sum_M up >= T_dn - ceil(2^60/n)`. After that the search is exactly the list mode of 2.5, which needs only that the list
contains the `n` of every solution below the node. (In list mode every candidate is re-tested at every filter step, so
the root list need not be minimal; it must be complete.)

*Enumeration (exact).* `nb = 9`: the primes of index `< nb` (2..23) are the only ones with `E_q > 1` (checked by the
program). Write `n = a b`, `a` = product of a set `A` of primes of index `>= nb` (exponent 1), `b` over all exponent
vectors of the primes `< 29` (`B` side, 102,060 values for L = 1140). For a prime `q in A` the cost depends only on
`x_q = n/q mod q`: `inCost_q(x) = L_q[-1/x - s0_q]`; for `q` not in `A`: `out_q = L_q[-s0_q]`; `minIn_q = min_x inCost_q`.

* The sets `A` are enumerated by a DFS, largest prime first ("next chosen prime" loop). A branch is cut when
  `(out-costs of the primes already skipped) + sum_{q in A} minIn_q + sum_{undecided} min(out, minIn) + lowMin > lim`,
  with `lowMin = sum over the big primes < 29 of min_R L_q[R]` and
  `lim = bS + ceil(2^60/max(a_cur, L+1))`, `a_cur` = product of the primes chosen so far (evaluated for the first three
  primes of `A`, kept afterwards; `lim <= bmax := bS + ceil(2^60/(L+1))`). All terms on the left are lower bounds of the
  true costs; every `n` below the branch is a multiple of `a_cur`, so `n >= max(a_cur, L+1)` and `lim` is an upper bound
  of the right-hand side of the defining inequality: no `n in V` is lost.
* For a complete set `A` with `|A| >= 2`, let `p1 > p2` be its two largest primes and `rem = bmax - (lower bound of A)`.
  For every pair of residues `(x1, x2)` with `inCost_{p1}(x1) - minIn_{p1} + inCost_{p2}(x2) - minIn_{p2} <= rem` (lists
  sorted by cost), `b` must satisfy `b = x1 (a/p1)^{-1} (mod p1)` and `b = x2 (a/p2)^{-1} (mod p2)`; these `b` are read
  from a table of the `B` side bucketed by `(b mod p1, b mod p2)` (built once per pair `(p1, p2)`). An `n in V` has
  residues `(x1, x2)` satisfying that inequality, so its `b` is found in the corresponding bucket.
  For `|A| <= 1` all `b` are tried. (`rem` is computed with `lim` instead of `bmax`; same argument.)
* Residues modulo the primes of `A` are stored as discrete logarithms (one primitive root per prime, tables `lg`, `lgp`,
  `blog`), so that products become additions and the inner loops contain no division; `b = x (a/p)^{-1}` becomes
  `log b = log x - log(a/p) (mod p-1)`. This is a change of representation only (all residues involved are units).
* Each `(A, b)` is then checked prime by prime (costs of the other primes of `A`, cut when the partial sum plus the
  remaining lower bounds exceeds `bmax`), and every survivor is re-tested by `rootTest()`, which evaluates the defining
  inequality of `V` from scratch. So the output is exactly `V` provided the enumeration is complete.
* Parallel/resumable: one task per pair `(p1, p2)` (plus `|A| <= 1`); finished tasks and their candidates are appended
  to `PREFIX.root`.

*Complexity.* Number of DFS nodes = number of sets `A` whose lower bound fits the budget (K = 42: 7.3*10^9 with the
per-node limit, 1.2*10^10 with `bmax`; K = 43: see section 7), each with about one table lookup; the `B` table has
`|B|/(p1 p2)` entries per bucket.

*Validation.* `ROOTCHECK=1` compares the list with a plain enumeration of all `n` (all subsets of primes, all exponents,
at most `--nprimes` primes) tested by `rootTest()`; used in every brute-force gate run and at real scale (L = 1140,
K = 43) with `--nprimes 3, 4, 5`: 455 / 2,548 / 9,494 candidates, each list identical to the brute force over
284,581 / 8,298,175 / 191,237,821 integers `n`. See section 3 for the other gates of this mode.

## 3. Gates (all passed with the final binary; logs in `runs/gates.log`)

| gate | what | result |
|---|---|---|
| brute force | `tests/brute_gate.py`: random small cases (L in 30..120, k = 3..7, J in {0,1}, targets = sums of random antichains (+1/n) or simple fractions); engine output must equal plain enumeration; option variants: default, `--noprune`, `--forcesplit`, `--budgetnodes`, `--cmax 1`, `--cmax 1e8`, `--first lo hi`, `--noloss`, and for J = 1 five `--rootlist` variants | 0 mismatches in every run (680 + 345 + 84 runs with the final binary; earlier binaries: 540 + 270 and more) |
| 48+0 | all 48-term semiprime solutions with all elements <= 1140 (independent list `../solutions48.txt`, 620 sets) | exactly the 28 sets |
| 47+1 | the same list, one element > 1140 (`--nprimes 2`) | exactly the 72 sets |
| resume | 47+1 run interrupted every second with `--ckpt` | same 72 sets, no duplicates |
| planted | `tests/plant_gate.py`: random M in the value window of the real problem (+ random n), target = its sum; the engine must find the planted set and every reported set must verify exactly | J = 0: 3/3; J = 1: all found (see gates.log) |
| mutation | five deliberately wrong pruning rules (deficit weight 1 instead of 1/2; SURmax doubled; need table +1; value bound too tight; join budget halved) | every mutant is rejected by the 48-term gate; 3 by brute force, 4 by the planted gate |
| root list (2.10) | `ROOTCHECK=1`: the root list must equal the plain enumeration of all `n` tested by `rootTest()` — in every brute-force case (all primes) and at L = 1140, K = 43 for `n` with at most 3 / 4 / 5 primes | identical: 455 / 2,548 / 9,494 candidates out of 284,581 / 8,298,175 / 191,237,821 integers |
| root list, search | brute force with `--rootlist` variants (incl. `--big`: L up to 120); 47+1 list in root-list mode; planted 41+1 (K = 42 window, shift 1/100 and full slack) and planted 42+1 (K = 43 window, shift 1/100) with `--rootlist`; K = 42, 41+1 complete in both modes | 0 mismatches; exactly the 72 sets; all planted sets found; 0 solutions in both modes (1,190 root candidates) |
| mutation, root enumerator | `tests/mutate_root.sh`: 7 deliberately wrong rules (per-node limit too small; skipped primes overcharged; wrong bucket; sign of the residue; third-prime budget halved; in-cost lower bound inflated; B-side bound doubled) | all 7 rejected by `ROOTCHECK` at K = 43 scale (`n` with <= 4 primes) |
| fixer solver of `plain_search` (9.2) | `tests/mitm_gate.sh`: `MITM=1` and `HYBRID=2000` against the standard solver on six families/slices (J = 3, 4, 5) | identical solution sets (60 / 2 / 2 / 6 / 0 / 0 and 60 / 0 / 0 / 1 / 0 / 0) |
| old shapes | 38+4, 39+3, 40+2 ("no solution"), the 12 known 43-sets, `./plain_search 47 44 5 400 4` (60 sets) | these shapes have J >= 2 and belong to `complete_search.cpp`/`plain_search.cpp`; see section 5 |

## 4. K = 42 (L = 1140): the two open cases

* **(b) 42 + 0, any elements** (`./padic_search 1140 42 0`): the root is cut by 2.7 (the residue conditions "all states
  0" cost more than the whole slack). Independent confirmations: `--noloss` (value bounds and exact states only):
  17,985 nodes, no solution; `--noloss --noprune`: 68,772 nodes, no solution. Logs `runs/k42_J0*.log`.
  This re-proves in particular the "semiprime theorem" used before (42 semiprimes) without assuming it.
* **(a) 41 + 1** (`./padic_search 1140 42 1`): complete, no solution; 230,116 nodes, 211,896 materialisations,
  2,010 candidates in total, 264 s on 4 threads. Log `runs/k42_J1.log`, checkpoint `runs/k42_J1.done`.

## 5. Decisions taken where the task was ambiguous

* **Gates for shapes with J >= 2.** The new engine treats J <= 1 (the two open cases have J <= 1). The gates
  "38+4, 39+3, 40+2 give no solution", "the 12 known 43-sets are recovered" and "`plain_search 47 44 5 400 4` gives 60 sets"
  concern shapes with 2..5 large elements; they stay the gates of `complete_search.cpp` / `plain_search.cpp` (README,
  `runs/run42_J*.txt`). For the new engine the corresponding real-scale gates are: the independent 48-term list (48+0 and
  47+1, set-for-set), planted solutions in the K = 42 value window, brute force on small analogues, and a mutation test.
* **Fixed sample of chunks for benchmarks.** The successive versions of the new engine use different search trees, so a
  common list of chunks does not exist; `runs/benchmarks.md` records, for each version, what was measured on case (a)
  in a fixed time and the resulting ETA, and the complete time of the final version.
* **Old-engine ETA for case (a).** Taken from the measured throughput of the same enumerator on 40+2 and the number of
  main sets in the 41+1 window quoted in the README.
* **Lower bound 42.** Not assumed any more: re-proved computationally (section 6).
* **Checkpoints.** `--budget 10`: a task that runs longer than 10 s is split, so at most 10 s per thread are lost when a
  run is interrupted; solutions are written before the task is marked done (duplicates after a crash are removed by
  `sort -u`).

## 6. Lower bound: no solution with K <= 41 elements (L = 1140)

`ub_m` = upper bound of the reciprocal sum of an m-antichain of integers <= 1140 with >= 2 prime factors (2.6); a
solution with J elements > 1140 needs `ub_{K-J} + J/1141 >= 1`. Output of `./padic_search 1140 K J` (value bound only
for J >= 2):

| K | shapes excluded by the value bound | shapes searched | result |
|---|---|---|---|
| <= 37 | all: `max_m (ub_m + (K-m)/1141) < 1` for every K = 2..37 (`runs/ubtable.log`, `UBTABLE=1 ./padic_search 1140 K 0`) | - | impossible |
| 38 | J >= 1 | J = 0 (`runs/k38_J0.log`) | no solution |
| 39 | J >= 2 | J = 0, 1 (`runs/k39_J0.log`, `k39_J1.log`) | no solution |
| 40 | J >= 3 | J = 0, 1 (new engine), J = 2 (`complete_search`: 171 main sets, no admissible X; `runs/run40_J2_L1140.txt`) | no solution |
| 41 | J >= 4 | J = 0, 1 (new engine; J = 1: 13,896 nodes, 48 s), J = 2 (961,585 main sets + 330,660 for the 667 sets X), J = 3 (2,007 main sets + 1 for X = {268}); `runs/run41_*.txt` | no solution |

`xsets.py K J` lists the admissible non-semiprime sets X for `complete_search` (K = 41: J = 3: 1 set, J = 2: 667 sets;
K = 40, J = 2: none). No run reported UNRESOLVED or OVERFLOW cases.

## 7. K = 43 (L = 1140): shapes with at most one element > 1140, and J >= 6

Goal 1 is settled (sections 4 and 6: no solution with K <= 42; explicit 43-element sets): **the minimum is 43.**
Goal 2 asks for all 43-element solutions. Shapes are again classified by `J` = number of elements `> 1140`.

Value bounds for K = 43 (`UBTABLE=1 ./padic_search 1140 43 0`, `runs/ubtable.log`; `ub_m` as in 2.6, in units 2^-60):

| J | `ub_{43-J} - 1` | `ub_{43-J} + J/1141 - 1` (slack of the shape) | |
|---|---|---|---|
| 0 | 0.03755 | 0.03755 | searched (below) |
| 1 | 0.03056 | 0.03144 | searched (below) |
| 2 | 0.02352 | 0.02527 | not decided by the value bound |
| 3 | 0.01643 | 0.01906 | not decided by the value bound |
| 4 | 0.00896 | 0.01247 | not decided by the value bound (41,529 of the 42,148 known sets have this shape; sections 10, 11) |
| 5 | 0.00144 | 0.00583 | not decided by the value bound |
| >= 6 | <= -0.00631 | <= -0.00105 | **impossible** (`ub_37 + 6/1141 < 1`, and `ub_m + (43-m)/1141` decreases further for `m < 37`) |

* **43 + 0** (`./padic_search 1140 43 0`, `runs/k43_J0.log`): complete, **no solution**; 1,612 nodes with the loss bound,
  86,988 nodes with `--noloss` (independent confirmation, `runs/k43_J0_noloss.log`).
* **42 + 1**: the M-first search of 2.4/2.5 is not feasible (`runs/k43_J1_umode.log`: 9 ppm of the tree in 520 s);
  the root-list mode 2.10 is used: `./padic_search 1140 43 1 --rootlist` in checkpointed chunks
  (`runs/k43_J1_rootlist.log`, `.root.gz`, `.done`, `.sol`).
  **Result: complete, no solution.** Root list: 4,561 tasks, 4.16*10^11 enumeration nodes, 3.68*10^11 table lookups,
  5.60*10^11 pair checks, **286,844 candidates** `n`, 5,405 s on 4 threads (11 chunks). List-mode search over these
  candidates: 1,742,124 nodes, 478 tasks (1 split), 0 leaves, 22 s. Total 5,427 s wall = 6.0 thread-hours.

Consequently **every 43-element solution has between 2 and 5 elements > 1140.**

Gates for this mode at this scale (section 3): root list = brute force for all `n` with at most 3, 4, 5 primes
(455 / 2,548 / 9,494 candidates out of 2.8*10^5 / 8.3*10^6 / 1.9*10^8 integers), mutation test of the enumerator (7 wrong
rules, all rejected), planted solutions in the K = 43 value window, the 47+1 list of the 48-term problem, and the
K = 42 comparison (root-list mode and M-first mode both complete with 0 solutions; 1,190 root candidates).

## 8. Goal 2 (all 43-element solutions): what is proved, what is not, and why (hard blocker for J = 2..5)

**Proved (exhaustive searches):** a 43-element solution has exactly 2, 3, 4 or 5 elements `> 1140`
(J >= 6: value bound; J = 0 and J = 1: complete searches of section 7).

**Not proved: completeness of the list for J = 2, 3, 4, 5.** I did not find an exact method that finishes these four
shapes on this machine within days, let alone the 12 h target; the reasons are recorded here so that the decision can
be re-examined.

1. *Main-set-first* (the method of `complete_search.cpp`: enumerate every main set `M` in the value window
   `1 - J/1141 <= sum_M < 1`, then solve `sum_{i<=J} 1/n_i = 1 - sum_M` exactly). The number of main sets grows by a
   factor of about 3..3000 from K = 42 to K = 43, because the slack of every shape grows by `ub_k - ub_{k-1} - 1/1141`,
   about 0.0062 (table of section 7; the K = 42 shape with one large element fewer has almost the same slack as the
   K = 43 shape). Measured for K = 42 (README): 10,611 / 23,315,868 / 987,428,295 semiprime main sets for
   38+4 / 39+3 / 40+2, and about 2*10^12 for 41+1. Hence for K = 43, by the slack correspondence
   (K = 43, J) <-> (K = 42, J-1) (slack 0.00583 vs 0.00495; 0.01247 vs 0.01159; 0.01906 vs 0.01818; 0.02527 vs 0.02439):

   | shape | main sets (semiprime only; estimate) | measured cost per main set (old program, K = 42) | ETA on 4 cores |
   |---|---|---|---|
   | 38 + 5 | a few 10^4 | no solver for 5 free elements (`complete_search` handles J <= 4) | - |
   | 39 + 4 | about 3*10^7 | 0.29 thread-s (38+4: 10,611 sets in 13 min on 4 threads) | about 25 days |
   | 40 + 3 | about 3*10^9 | 1.2*10^-4 thread-s (39+3: 23.3M sets in 16 min on 3 threads) | about 1 day |
   | 41 + 2 | more than 4*10^12 | 3.8*10^-6 thread-s (40+2: 987M sets in 21 min on 3 threads) | about 45 days |

   plus the runs for the main sets with non-semiprime elements (for K = 42 these doubled the work).
2. *Why the new engine does not transfer.* For J = 1 the large element is a function of `M` (2.3) and of very special
   form; both the M-first pruning (U-mode, lists) and the root list 2.10 use that a single `n` has to satisfy one
   congruence per prime of `U`. For J >= 2 the required residue at a prime only constrains the *sum* of the polar parts
   of the large elements:
   * M-first: with two or more free large elements a non-zero final state does not determine any of them (it only has
     to be covered by one of J elements whose prime sets are independent in the graph of `M`), so essentially only the
     value bound prunes; the tree is the 4*10^12-set window above (and already for J = 1, K = 43, where `n` is forced,
     the M-first search managed 9 ppm in 520 s).
   * Large-elements-first (analogue of the root list): the loss test depends only on `rho = sum 1/n_i = a/D`
     (`R_q = -a (D/q)^{-1} mod q`); for J = 1, `a = 1`. For J >= 2 the candidates are tuples. In the simplest case
     (no big prime shared by two large elements) the cost of a tuple is `O + sum_i delta(n_i)`, where `O` = cost of the
     pattern "all primes out" (33,042 units of 2^-20 in the K = 43, J = 1 tables; more than every budget) and
     `delta(n)` = (in-costs of the primes of `n`) - (their out-costs). The single-`n` lists `S(theta) = {n : delta(n) <= theta}`
     grow by a factor of about 2.1 per 1,000 units (1,190 candidates at budget 25,580; 286,844 at 32,964), and
     `S(0)` already holds about 3*10^5 *neutral* integers (23-smooth numbers and the like: no cost, no gain). A J-tuple
     needs `sum delta(n_i) <= budget - O`; counting the combinations of one or two "strong" elements with neutral ones
     gives of the order of 10^10 pairs for J = 2 and 10^12..10^15 tuples for J = 3, 4, before the cases with shared
     big primes (joint residues) and cancelled primes (`n_1 = g u`, `n_2 = g v` with `g` containing primes that divide
     `u + v`, possibly outside the table or beyond the exponent caps) are added. The loss test has no grip on the
     neutral elements; they are constrained only by the exact states at 2, 3, 5, 7, which depend on all of `M`.
     For J = 2 alone a pair engine (lists `S(theta)`, joint treatment of shared primes, one list-mode search per
     strong element) looks feasible in principle, but it is a new engine with new completeness proofs and gates, and
     J = 3, 4, 5 would still be open.
3. *Decision.* The complete enumeration is proved for the shapes with at most one large element (none exists) and for
   J >= 6 (none exists). For J = 2..5 the list `solutions_min.txt` contains **all solutions known** (section 10), each verified
   exactly; it is **not** proved complete, and `RESULT.md` says so explicitly. The constructive search
   (`plain_search.cpp`) was widened as far as the time allowed in order to make the list as long as possible; every run
   and its parameters are listed in section 9.

## 9. Constructive search for 43-element solutions (`plain_search.cpp`): families, runs, results

Nothing in this section is used for the minimum (43), and nothing here is a completeness statement about *all*
43-element solutions (section 8). The constructive search is exhaustive only inside explicitly defined families; it was
widened to make the list of known solutions as long as the time allowed (`runs/solutions_plain_search.txt`; since 2026-12-22
`solutions_min.txt` also contains an external list, section 10).

### 9.1 The family `F(B, W, J)` and why the search inside it is exhaustive

`F(B, W, J)` (for K = 43) is the set of all `T = C u F` with

* `C` ("core"): `43 - J` distinct squarefree semiprimes `p q`, `p < q <= B`, with `1 - 1/W <= sum_C 1/c < 1`;
* `rho = 1 - sum_C 1/c = a/D` in lowest terms (`D` divides the primorial `D0` of `B`, so `D` is squarefree);
* `F` ("fixers"): `J` distinct squarefree integers `n | D`, `n <= 10^30`, each with at least 3 prime factors, with
  `sum_F 1/n = rho`, such that no element of `C` divides a fixer and no fixer divides another fixer.

Every such `T` is an antichain with reciprocal sum 1 (two distinct semiprimes do not divide each other; a number with
at least 3 prime factors does not divide a semiprime; the other two kinds of divisibility are excluded explicitly), and
every set printed is in addition checked by both verifiers. If all fixers are `> 1140` then `rho < J/1141`, so
`W = 285` (J = 4) and `W = 228` (J = 5) are the *full* windows for fixers above 1140; `W = 3000` is a restriction.
The window is exact: the program keeps the cores with `N >= D0 - floor(D0/W)` (`N = D0 * sum_C 1/c`), and since `W`
does not divide `D0` this is the same as `sum_C 1/c >= 1 - 1/W`.

*Cores.* DFS over the items `p q` in increasing order with the exact suffix bound `best[pos][need]` (largest sum of
`need` further items); all sums are integers over the common denominator `D0 <= primorial(101) = 2.3*10^38 < 2^128`
(this is why `B <= 101`). Exhaustive by construction. `NEWP=p0` keeps the cores with a prime `> p0`, so that
`F(B', W, J)` is the disjoint union of `F(B, W, J)` and the `NEWP=B` part of the run with bound `B'`
(checked on the counts: 403,718 + 95,082 = 498,800 and 498,800 + 34,381 = 533,181).

*Fixers.* With `c = D/n` the condition is `sum c = a` over the list `cs` of admissible `c` (admissible = `n` squarefree
divisor of `D`, at least 3 primes, prime set independent in the graph of `C`, `n <= 10^30`), no two nested.
The standard solver takes the terms in decreasing order (`left * c >= rem`, `c < rem`, binary search for the last
term) and has a work cap (default 2*10^9 steps per core); a core that hits the cap is reported ("capped") and its
index is written to `runs/NAME.capped` — a capped core is *not* exhausted.

### 9.2 Design note: meet-in-the-middle fixer solver (`MITM=k`, `HYBRID=w`) — exact, no cap

*Why.* 12 cores of the runs below hit the cap: their `D` has 18..21 primes and 41,072..180,039 admissible fixers,
and the standard solver is cubic in practice (the 8 capped cores of the B = 83 run did not finish within 9 minutes on
4 threads even with the cap raised to 10^11).

*Algorithm* (`Solver::solveMITM`, all solutions with exactly `Lt` terms, `3 <= Lt <= 5`). Order a solution as
`c_{i_1} > ... > c_{i_Lt}` and split it into the top part (`Lt - 2` terms) and the bottom pair `(k, l)`.
For the top part only the necessary bounds `c_{i_m} < r_m` and `(Lt - m + 1) c_{i_m} >= r_m` are used
(`r_m` = what is left before the m-th term; the m-th term is the largest of the remaining `Lt - m + 1`).
Both parts are joined on the residue of their sum modulo the prime `MH = 1009` (which does not divide `D`): for each
`t in [0, MH)` the top parts with sum `= t (mod MH)` are put into a hash table keyed by `s = a - (top sum)`; then all
pairs `k > l` with `c_k + c_l = a - t (mod MH)` are generated from the residue classes of the single `c` (for each `k`
the partner must lie in one residue class), restricted to `smin <= c_k + c_l <= smax` (the range of the keys in the
table, which also gives `2 c_k > smin`, `c_k < smax`), and looked up. A hit is accepted only after the exact test:
equal 128-bit key, `i_{Lt-2} > k`, pairwise non-nested. The cost is (number of top parts) + (number of pairs in the
range) instead of their product. Solutions with at most 2 terms come from the standard solver (linear).
*Exactness.* Every solution with `Lt` terms has exactly one decomposition top part / bottom pair; its top part satisfies
the bounds, lies in the bucket `t = (top sum) mod MH`, and its bottom pair has the complementary residue and a sum
equal to a key of that bucket, hence inside `[smin, smax]`; nothing else is pruned (in particular "nested" is tested
only at the end). So the solver returns exactly the solutions with `Lt` terms; `Lt = J, ..., 3` plus the at-most-2-term
call give all solutions with at most `J` terms, the same set as the standard solver without cap.
`HYBRID=w`: standard solver with cap `w`; a core that exceeds it is solved again from scratch by the exact solver.

*Gate* (`tests/mitm_gate.sh`, log in `runs/gates.log`): on six families/slices (J = 3, 4, 5; among them the 60-set gate
`47 44 5 400` and slices of `61 43 4 600` and `47 45 5 300`) the set of solutions with `MITM=1` and with `HYBRID=2000`
(529..13,330 fall-backs per case) is identical to that of the standard solver (no capped core in the standard runs).

*Speed.* The 8 capped cores of the B = 83 run: standard solver > 540 s x 4 threads without finishing any of them
(cap 10^11); exact solver 106 s in total (4 threads; 1.9..8.1 million top parts and 0.6..10.3 billion pairs per core).

### 9.3 Runs (all on 4 threads; logs `runs/NAME.log`, checkpoints `runs/NAME.slices`, solutions `runs/NAME.sol`)

| run | family / part | cores | slices | capped cores | solutions (43 elements) |
|---|---|---|---|---|---|
| `ps61_J4_full` | `F(61, 285, 4)` (full window) | 2,744,312 | 8/8 | 0 | 12 (exactly the sets of `solutions43.txt`) |
| `ps61_J5` | `F(61, 228, 5)` (full window) | 7,088 | 1/1 | 0 | 0 |
| `ps83_J4_w3000` | `F(83, 3000, 4)` | 403,718 | 48/48 | 8, all re-solved exactly (`ps83_J4_w3000.heavy.log`): 0 further solutions | 16 = the 12 + 4 new |
| `ps97_J4_w3000_new` | `F(97, 3000, 4)`, cores with a prime > 83 | 95,082 | 12/12 | 3, re-solved exactly (`.heavy.log`): 0 | 1 new |
| `ps101_J4_w3000_new` | `F(101, 3000, 4)`, cores with a prime > 97 (`HYBRID=2*10^7`, 700 cores by the exact solver) | 34,381 | 4/4 | 0 | 0 |
| `ps97_J5` | `F(97, 228, 5)` (full window) | 33,139 | 4/4 | 1, re-solved exactly (`ps97_J5.heavy.log`): 0 | 0 |
| `ps101_J5_new` | `F(101, 228, 5)`, cores with a prime > 97 | 716 | 1/1 | 0 | 0 |
| `ps83_J4_full` | `F(83, 285, 4)` (full window) — **abandoned**, only 9 of 64 slices | 23,665,597 | 9/64 | 0 | 0 in the 9 slices |

Total 20,673 s x 4 threads (23.0 thread-hours) for the slices, about 3 thread-hours more for the passes that located
the capped cores, the exact re-solving and the gates of 9.2.

### 9.4 What these runs establish

* `F(101, 3000, 4)` contains **exactly 17** sets (16 with all primes <= 83, one with the prime 97), and `F(61, 285, 4)`
  exactly 12; `F(101, 228, 5)` is **empty**. Exhaustive inside these families (no capped core is left).
* The 17 sets are the content of `runs/solutions_plain_search.txt`. All have shape 39 + 4 at L = 1140 (39 semiprimes <= 1140 and four
  squarefree elements > 1140 with at least 3 prime factors); their residues `rho` satisfy 4,704 <= 1/rho <= 5.4*10^7.
  Largest prime of the 5 new sets: 67, 71, 79, 83, 97.
* **The list is not complete and should not be expected to be**: new solutions kept appearing when the prime bound was
  raised (61 -> 67, 71, 79, 83, 97; none with largest prime 73, 89 or 101), the window `1/3000 < rho <= 1/285` was searched only for
  `B = 61` (and for 9/64 of `B = 83`), and the families do not contain solutions with non-squarefree elements, with
  elements having at least 3 prime factors below 1141 other than fixers, with fixers not dividing `D` (shared primes that
  cancel), with primes > 101, or with 2 or 3 large elements (J = 2, 3: the numbers of cores are too large; the
  enumeration runs out of memory).

### 9.5 Decisions and incidents during these runs

* *Window 1/3000 instead of the full window for B > 61.* The full-window run for `B = 83` needs 64 slices of about
  5 minutes (5.2 h) and found nothing in 9 slices (and the full window for `B = 61`, 2.7 million cores, contains no
  solution with `1/rho < 4,894`), while all known solutions have `1/rho >= 4,704`; the time was spent on `W = 3000` up
  to `B = 101` instead (5 new solutions). The 9 finished slices are kept (`runs/ps83_J4_full.*`); the run can be resumed
  with `./run_plain.sh ps83_J4_full 64 83 43 4 285` (about 290 s per slice with the standard solver; `HYBRID=2*10^6` was
  slower on this family: 421 s for slice 8, because most of its cores are small).
* *Where the constructive search stops.* It has no natural end (section 8: completeness is out of reach), so it was
  stopped when the families `F(101, 3000, 4)` and `F(101, 228, 5)` were exhausted; `B > 101` needs a wider integer type
  for the common denominator (the primorial of 103 exceeds 2^128).
* *Capped cores.* First reported as capped (work cap 2*10^9), then located (`CAPLOG`), then re-solved exactly with the
  new solver of 9.2 instead of raising the cap (which did not terminate).
* *Slices longer than the 9-minute rule.* One slice of `ps83_J4_w3000` (when run with 4 slices) and the last slice of
  `ps101_J4_w3000_new` (635 s) exceeded the foreground limit; the first run was restarted with 48 slices, the second
  finished in the background before the limit of the harness. Every slice is recorded only after it completed.
* *Worker restart.* The session's worker was restarted once during `ps83_J4_w3000`; the interrupted slice was simply run
  again (slices are recorded in `runs/NAME.slices` after completion; solutions are de-duplicated by `sort -u`).
* *Binaries.* `ac`, `padic_search`, `plain_search`, `verify_antichain` were removed from version control (`.gitignore`);
  build commands are in the README / RESULT.md.

## 10. External list of 43-element solutions (2026-12-22)

*What.* The repository owner supplied a list of 40,046 sets of 43 integers (sha256 of the file
`bb40787b1685e6db8563be8afb1f849486059b9e255ec51ae334712e457fd487`), found by a search that is not part of this repository.
Nothing about that search is known or assumed here; the list is used only as a list of candidates, each checked exactly.

*Verification.* All 40,046 lines are valid and pairwise different (`verify_antichain.py`, `verify_antichain.cpp`,
`verify_crt.cpp`). `solutions_min.txt` is the union with the 17 sets of section 9: 11 are common, 6 are only in ours
(`runs/solutions_not_in_external.txt`), total **40,052**. The external file is recovered byte for byte by
`grep -vxFf runs/solutions_not_in_external.txt solutions_min.txt` (this still holds after section 11: that file now
also contains the 2,096 sets found there, 2,102 sets in all).

*The old C++ verifier was not adequate.* Elements of the external list have up to 51 digits. `verify_antichain.cpp` (128-bit
at that time) rejected 18,705 of the 40,046 valid lines: 18,624 with "lcm does not fit in 120 bits", and 81 with "one element
divides another", which was false: the parser wrapped modulo 2^128. The same defect could make it *accept* an invalid set
(all 12 sets of `solutions43.txt` with 2^128 added to one element were accepted). The 17 sets it had certified for this repository
have elements of at most 16 digits, so no earlier statement is affected. It was rewritten with arbitrary-size integers (`--selftest` checks the long
division on extreme operands), `verify_crt.cpp` was added as a second method, and `tests/verifier_gate.py` plants 14 kinds of
defects (among them +2^32, +2^64, +2^128, and sets with sum 1 that are not antichains) in small and very large solutions:
all three verifiers accept exactly the valid lines (log in `runs/gates.log`).

*Method of `verify_crt.cpp`.* With `P = prod t` and `N = sum P/t - P`: `sum 1/t = 1` iff `N = 0`; `|N| < K P`. `N` is computed modulo
`m` distinct primes above 2^60 with `2^(60 m) > K P`; if all residues are 0 then `prod p_j` divides `N` and `|N| < prod p_j`, so
`N = 0`. This is a proof, not a probabilistic test.

*Cross-checks of our own statements* (`tests/classify_solutions.py`, output `runs/solutions_min_shapes.log`). The list is
independent evidence, because one counterexample in it would refute a proved or exhausted statement (numbers updated for
the 42,148 sets after section 11; the checks were also passed by the 40,052 sets of this section):

| statement | sets of the merged list | agrees |
|---|---|---|
| a 43-element solution has 2..5 elements > 1140 (section 7) | 2 / 202 / 41,529 / 415 sets with 2 / 3 / 4 / 5 | yes |
| no element is a prime power (L1) | 104,189 different elements (99,749 in the 40,052 sets) | yes |
| `F(101,3000,4)`, `F(61,285,4)`, `F(101,228,5)` contain only the 17 known sets (9.4) | 17 sets in these families, all known | yes |

*What the list shows* (the 40,052 sets of this section; section 11 adds 2,096).

* All four open shapes J = 2, 3, 4, 5 do occur, so none of them can be excluded by a better bound.
* The families of section 9 miss almost everything: in 39,990 sets a large element does not divide the denominator `D` of
  `1 - sum(small part)`, i.e. the large elements share prime powers that cancel in their sum. Only 62 sets are free of this.
* The sets are concentrated: 79 different small parts (elements <= 1140) occur, and 38,029 sets have the same small part (39
  elements, `1 - sum = 1717626718/201517442948998187`). For one small part, the solutions are the ways to write one
  fraction as a sum of few unit fractions, so a long list says little about how many small parts have solutions.
* The list is not complete (it lacks 6 sets of section 9), and the merged list is not claimed to be. The number of
  43-element solutions is at least 40,052; the exact number is unknown.

## 11. Search for more 43-element solutions (2026-12-22): new small parts, siblings of known sets

*Goal.* More explicit 43-element solutions; the complete list stays open (section 8). Everything here is a *search*: the
programs may miss solutions, and every set they print was checked afterwards by the three verifiers of section 10 before
it entered `solutions_min.txt`. Result: **2,096 new sets** (2,073 with `J = 4`, 23 with `J = 5`; list
`runs/solutions_more_search.txt`), total **42,148**, all valid by `verify_antichain.py`, `verify_antichain.cpp` and
`verify_crt.cpp`; the cross-checks of section 10 (shapes, prime powers, exhausted families) hold for all of them.

Notation: `T = S u {n_1..n_J}`, `S` = the elements `<= 1140` (the *small part*), `rho = 1 - sum_S 1/s = a/b` in lowest
terms, `sum 1/n_i = rho`.

### 11.1 `more_search.py` + `mitm2.cpp`: one small part, structured prefix + exact two-term step

* *Prefix elements* (all but the last two): `n = d*q`, `d` a divisor of the current denominator `b` whose primes are
  independent in the graph of `S` (edge `p - q` iff `pq` in `S`), `q = q0 + t`, `q0 = floor(b/(d a)) + 1`, `t < TMAX`
  (`t < TLAST` for the last prefix element). The remainder `a/b - 1/n` is reduced *before* it is compared with the bounds
  `EMID` (middle elements) and `EMAX` (last prefix element). Coincidental cancellation is frequent: comparing the
  unreduced numerator lost more than half of the solutions (79 known parts: 5,987 sets before the change, 12,586 after).
* *Two-term step* `e/M = 1/x + 1/y`: `x = (M+u)/e`, `y = (M+v)/e`, `uv = M^2`, `u < M`, `u = -M (mod e)`. Every prime of
  `u` divides `x`, every prime of `v` divides `y`, so both prime sets must be independent. `mitm2.cpp` (`libmitm2.so`,
  called through ctypes) splits the primes of `M` into two halves, enumerates the exponent vectors of each half with the
  independence pruning, joins on the residue mod `e`, decides `u < M` exactly (512-bit products) and screens `s | x`,
  `s | y` for every `s` in `S` exactly via residues mod `s e`. Range: at most 63 primes, `M < 2^255`, `e max(S) < 2^62`;
  outside it the pure-Python solver is used. Each survivor is re-checked in Python (`uv = M^2`, divisibility) and the
  whole 43-set for the antichain property before it is printed. No floating point.
* Gate `tests/more_search_gate.sh` (log in `runs/gates.log`): on the most frequent part (`EMAX = 30000`, `TMAX = 2`) the C++
  and the Python two-term solvers print the same 9,585 sets, all valid by the three verifiers; `reseed.py` depth 0
  reproduces all of them from the sets themselves.
* Batch mode (`--batch w/W`) runs a list of parts with a time limit per part and records each finished part in
  `OUT.w<w>.done` (resumable).

### 11.2 New small parts

* `parts_gen.py`: the 23 smallest squarefree semiprimes plus semiprimes from `(82, 1140]`, `0 < rho <= EPS`, optionally
  with the primes 2, 3, 5, 7 cancelled from the denominator (floating point only to prune the enumeration; every part is
  checked exactly). `parts_neighbors.py`: one element of a known part swapped, dropped or added, `rho <= 1/1200` and
  numerator of `rho` at most `AMAX` (exact).
* Productive parts are rare. Of 1,994 parts with `J = 4` (`rho <= 10^-4`, 2, 3, 5, 7 cancelled) 9 have solutions (24
  sets, 31 after reseeding); 5,999 parts with `J = 3`, 1,231 neighbour parts and 19,521 parts with `J = 2`
  (`rho <= 10^-7`) gave none. Reason (measured): what makes the known parts rich is not a small `rho` but a denominator
  with many primes *and* a first element after which the remainder again has a smooth denominator (the richest prefix,
  `n_1 = 117323189` on the most frequent part, carries 20,404 sets; its remainder numerator is 30,226,095 with 14 primes
  in the denominator). The known parts were found from solutions, so they are a biased sample; random parts near them are
  mostly empty.

### 11.3 `reseed.py`, `reseed_loop.sh`: siblings of known solutions

For a known `T`, keep `J - 2 - depth` of its large elements as a fixed prefix `P` and solve the rest completely:
depth 0 = all two-term solutions of `rho - sum_P 1/p` (C++ range only), depth 1 = one structured element and then the
two-term step, depth 2 = two structured elements. Seeds `(S, P)` are deduplicated; `reseed_loop.sh` iterates (the new
sets of one generation are the seeds of the next) until a generation finds nothing new. Logs `runs/more/reseed_loop1.log`,
`runs/more/reseed_loop2.log`.

### 11.4 Runs and yield (each new set counted once, at the first step that found it)

| step | new sets |
|---|---|
| `more_search` on the 79 known parts (`EMAX 1e5`, `TMAX 2`, `EMID 1e12`, at most 60 s per part) | 392 |
| `more_search` on 1,994 generated parts with `J = 4` (11.2) | 24 |
| `more_search` with deeper parameters on two known parts (`EMAX 1e6` or `TMAX 8` or `TLAST 4`) | 96 |
| `reseed.py` depth 0 on all sets (222,439 seeds, 93 s on 4 cores) | 1,299 |
| `reseed.py` depth 1 tests on a 2,000-set sample (`EMAX 1e5`/`1e6`, `TLAST 1`/`3`/`10`) | 43 |
| `reseed_loop.sh` depth 0 + 1 (`EMAX 1e6`) on the whole pool, generations 1-3 (its log: 188, 6, 0 new against its pool; 2 of these are credited to the sample row, whose `TLAST 10` test ran later) | 192 |
| `J = 5`: depth 2 on the 404 `J = 5` sets; one `J = 5` part on 4 workers | 8 |
| richest prefix: depth 1 with `EMAX` up to `1e11` and `TLAST` up to 100 (1,600 thread-s) | 30 |
| depth 1 with `TLAST 10` on the whole pool (stopped after 30 min on 4 cores) and 2 generations after it | 12 |
| **total** | **2,096** |

The yield fell steeply: after the first depth-0 pass, every further hour of 4-core time gave tens of sets, not
thousands. This says only that the neighbourhood of the known sets is nearly exhausted *for these methods* (structured
prefix elements, exact two-term step); it says nothing about how many 43-element solutions exist elsewhere. CPU time of
all runs of this section: about 6.5 thread-hours.

*Decisions.* (1) The external sets were used as seeds; the new sets are counted as found here because no external list
contains them, but they are siblings of external sets in most cases (2,065 of the 2,096 lie on one of the 79 small parts
of section 10). (2) Runs were stopped when their yield fell to a few sets per 10 minutes of 4-core time.
