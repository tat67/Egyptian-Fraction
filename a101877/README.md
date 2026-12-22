# OEIS A101877: the least largest denominator of a sum of distinct unit fractions equal to n

**a(10) = 22795 and a(11) = 60593.** The computer-assisted proofs below pair an explicit set at each maximum with an independently checked exclusion of every smaller maximum.

**Model attribution.** According to the project maintainer, **Claude** was used for the computations through **a(9)**, and **GPT-6.3** was used to determine the exact values of **a(10)** and **a(11)**.

[OEIS A101877](https://oeis.org/A101877) asks for the least integer $k$ for which a set $S$ of distinct positive integers satisfies

$$
\max S=k, \qquad \sum_{x\in S}\frac{1}{x}=n.
$$

## Verify the two new terms

Run these commands from the repository root with Python 3.9+ and a C++17 compiler such as GCC. The default check needs only the Python standard library and the standalone integer verifier.

```sh
cd a101877
python3 exact/run.py
```

The command checks the two examples for each term using exact fractions and a separate integer identity. It then unpacks the proof archives and checks every branch, inequality and remaining sum. A successful run prints both lines below.

```text
VERIFIED  a(10) = 22795
VERIFIED  a(11) = 60593
```

* `python3 exact/run.py --upper-only` checks the witnesses with Python alone.
* `python3 exact/run.py --reconstruct` also recreates the alternate witnesses from 197 saved choices.
* `python3 exact/run.py --rebuild --search` regenerates both proof trees and runs the witness search without using the saved choices.
* `python3 exact/test.py` checks known feasible cases, compares local bounds with exhaustive enumeration, and rejects malformed or insufficient proofs.

See the [algorithm, proof and measurements](exact/README.md) and the [verification log](runs/exact-replay.txt). The [2026-12-04 report](../RESULT.md) documents the earlier bounds. On the test machine the full rebuild took 202.678 seconds, and the default verification took 35.779 seconds including compilation.

## Results

The first eleven terms from these computations are **1, 6, 24, 65, 184, 469, 1243, 3228, 8498, 22795, 60593**.

### Example witness files (n = 1..11)

Each witness lists all its denominators, comma separated in increasing order. The final column excludes every maximum through $a(n)-1$.

| n | a(n) | Example witness | Terms in the set | Lower bound |
|---:|---:|---|---:|---|
| 1 | 1 | [Set](witnesses/witness_n1_max1.txt) | 1 | Positive denominators |
| 2 | 6 | [Set](witnesses/witness_n2_max6.txt) | 4 | [Candidate sum below 2](runs/validation.txt) |
| 3 | 24 | [Set](witnesses/witness_n3_max24.txt) | 13 | [Candidate sum below 3](runs/validation.txt) |
| 4 | 65 | [Set](witnesses/witness_n4_max65.txt) | 37 | [Root certificate at 64](certificates/cert_n4_K64.txt) |
| 5 | 184 | [Set](witnesses/witness_n5_max184.txt) | 106 | [Root certificate at 183](certificates/cert_n5_K183.txt) |
| 6 | 469 | [Set](witnesses/witness_n6_max469.txt) | 291 | [Root certificate at 468](certificates/cert_n6_K468.txt) |
| 7 | 1243 | [Set](witnesses/witness_n7_max1243.txt) | 805 | [Root certificate at 1242](certificates/cert_n7_K1242.txt) |
| 8 | 3228 | [Set](witnesses/witness_n8_max3228.txt) | 2190 | [Root certificate at 3227](certificates/cert_n8_K3227.txt) |
| 9 | 8498 | [Set](witnesses/witness_n9_max8498.txt) | 5966 | [Root certificate at 8497](certificates/cert_n9_K8497.txt) |
| 10 | **22795** | [Set](witnesses/witness_n10_max22795.txt) | 16,346 | [Proof tree at 22794](exact/proofs/a10-22794.ae2.xz) |
| 11 | **60593** | [Set](witnesses/witness_n11_max60593.txt) | 44,480 | [Proof tree at 60592](exact/proofs/a11-60592.ae2.xz) |

Run `python3 verify_witnesses.py` for an independent check of every file in [witnesses/](witnesses/), including the earlier examples with larger maxima. The [output](runs/verify_witnesses.txt) gives the exact sum and size of each set. Complete enumeration gave 1, 1, 1, 1, 16 and 224 minimal sets for n = 1 through 6, respectively. Counts for larger n remain unspecified.

### n = 10

The [first witness](witnesses/witness_n10_max22795.txt) has 16,346 denominators and the [reconstructed witness](exact/reconstructed/witness_n10_max22795.txt) has 16,332. Both sums equal 10. Their largest denominator is 22795.

At cap 22794 the checker verified 4,280 binary splits. Of 957 fully assigned cases, 941 had enough budget for further consideration. The final search visited 24,000 partial sums and ruled out all 941 cases.

### n = 11

The [first witness](witnesses/witness_n11_max60593.txt) has 44,480 denominators and the [reconstructed witness](exact/reconstructed/witness_n11_max60593.txt) has 44,422. Both sums equal 11. Their largest denominator is 60593.

At cap 60592 the checker verified 4,134 binary splits. Only four fully assigned cases reached the last test. The checker visited 11,098 partial sums and ruled out all four. This also excludes every smaller cap because every set allowed at a smaller cap is a subset of $\{1,\ldots,60592\}$.

### How the new computation works

The [new solver](exact/) searches for denominators to omit. It enforces the modular conditions from large prime powers first. Each denominator can affect at most two of these conditions. A separate dynamic program for each prime handles denominators that affect just one condition. Only 3,124 shared decisions for n = 10 and 9,271 for n = 11 remain in the respective lower-bound searches.

The search splits each shared cost between its two prime conditions. Independent minima give a lower bound. When either possible choice for a denominator makes the bound too high, the other choice is forced. Otherwise the search may split and must cover both branches. A final bounded sum search handles the denominators left out of the modular tests and all affordable changes to local choices.

The [standalone checker](exact/check.cpp) reconstructs the modular conditions and recomputes the bounds with integer arithmetic. The [witness finder](exact/find.cpp) uses belief propagation and a meet-in-the-middle search. The proof of each upper bound uses only the resulting integer list.

### Earlier computations

The [December 4 search](../RESULT.md) established the ranges 22795–22800 and 60592–60619 including its exhaustive runs. Its [benchmarks](../benchmarks.md), [design notes](../NOTES.md), [logs](../runs/) and [earlier README](https://github.com/tat67/Egyptian-Fraction/blob/bc2284a0eeab1a5eed42bcd7ab672f103de6099c/a101877/README.md#n--10) preserve that history. The newer proofs cover both caps directly and require no assumptions about those runs.

Earlier examples at [8500](witnesses/witness_n9_max8500.txt), [8502](witnesses/witness_n9_max8502.txt), [22800](witnesses/witness_n10_max22800.txt), [22820](witnesses/witness_n10_max22820.txt) and [60619](witnesses/witness_n11_max60619.txt) remain available. Further examples are in [fast/witnesses/](fast/witnesses/).

### a(9) = 8498

The full write-up is [`a101877_a9_verified.txt`](a101877_a9_verified.txt). That report comes from branch `claude/nifty-knuth-aj1lt7`, commits `3fd1c5f` and `6d27103`, and is reproduced unchanged.

* **Upper bound.** `witnesses/witness_n9_max8498.txt` lists 5966 distinct integers with maximum 8498 whose reciprocals sum to exactly 9. This is checked four ways:
  * with `fractions.Fraction`;
  * with the lcm identity Σ L/x = 9L, where L has 384 digits;
  * with sympy;
  * by the residue checks of both C++ solvers.
* **Nothing with maximum ≤ 8496.** Certificate `certificates/cert_n9_K8496_v2.txt`, margin 19,327,643,490 in units of 2^−48. The earlier `cert_n9_K8496.txt` is also valid, with margin 191,468,360.
* **Nothing with maximum 8497.** Certificate `certificates/cert_n9_K8497w.txt`, a root closure with 8497 forced into S, margin 4,008,227,003. It is checked with `verify_cert.py --forced-in 8497`. Before v2, this case rested on a 239-node branch and bound without a certificate.
* **A single certificate also suffices (new on this branch).** `./a101877_v2 prove 9 8497` closes at the root with margin 2,380,067,820. Its certificate `certificates/cert_n9_K8497.txt` shows that no S ⊆ [1..8497] has sum 9, which covers both cases above at once; it passes `verify_cert.py`.
* **One command.** `python3 verify_a9.py` re-checks the witness and the three certificates of the report from scratch in about 2 seconds.
* **How it was found.** v2 found the witness after 67 nodes in about 40 s on one core. v1 had stopped after about 38,300 nodes (82 minutes) without a decision, which left a(9) ∈ {8498, 8500}.

**Re-checked on this branch (2026-10-05).** All of these steps were rerun here:

| check | result |
|---|---|
| `python3 verify_a9.py` | `RESULT: a(9) = 8498 verified` |
| `./a101877_v2 prove 9 8496 cert=…` | root closure, margin 19,327,643,490; the certificate is **byte-identical** to `cert_n9_K8496_v2.txt` |
| `./a101877_v2 witness 9 8497 cert=…` | root closure, margin 4,008,227,003; the certificate is **byte-identical** to `cert_n9_K8497w.txt` |
| `./a101877_v2 witness 9 8498` | FOUND after 67 nodes and 15,847 DP passes; the set is **identical** to `witness_n9_max8498.txt` |
| `./a101877_v2 check 9 8498 …` | `VALID witness` |
| `./a101877_v2 prove 9 8497 cert=…` (new) | root closure, margin 2,380,067,820; `verify_cert.py`: VALID (`certificates/cert_n9_K8497.txt`) |
| `./validate_v2.sh` | n = 1..9 end to end: certificate at a(n) − 1 and witness at a(n), all VALID (`runs/validation_v2.txt`) |

The single-threaded search is deterministic, so identical output is expected.

### a(8) = 3228

* **Witness.** `witnesses/witness_n8_max3228.txt` lists 2190 distinct integers with maximum 3228 whose reciprocals sum to exactly 8. It is checked with `fractions.Fraction`, with an lcm integer computation, with sympy, and by the C++ residue check.
* **Lower bound.** Nothing with maximum ≤ 3227 exists. The certificate is `certificates/cert_n8_K3227.txt`, checked by `verify_cert.py`.
* **Consequence.** The earlier value 3231 was an overestimate. OEIS now lists 3228.
* **Where 3231 came from.** It rests on a "no solution" run of the [hvds/seq](https://github.com/hvds/seq/tree/master/A101877) C solver v9.7 at k = 3230. That solver ignores the carry between powers of the same prime: for example 1/512 + 1/2560 = 3/(2⁸·5) leaves a 2⁻⁸ digit that the 256 group must cancel. Its "independent" groups 128, 256 and 243 therefore get a residue condition that is too strong, and the solver discards the 3228 witness.
  * [`hvds_check/`](hvds_check/README.md) has the full explanation, a tracer that follows the witness through that solver, and a minimal patch with which the witness survives.

### a(7) = 1243

[`witnesses/witness_n7_max1243.txt`](witnesses/witness_n7_max1243.txt) lists, comma separated and in increasing order, **every** element of one set S with max(S) = 1243 = 11·113 and Σ_{x∈S} 1/x = 7. Nothing is omitted.

* **Size.** S has 805 distinct elements. The smallest is 1, the largest 1243.
* **Structure.** S contains every integer from 1 to 138, and no element of S has a prime factor larger than 173. Of the integers in [1..1243], 438 are not in S:
  * **375 non-candidates.** These cannot belong to any set in [1..1243] with an integral reciprocal sum (step 2 of the Method below). They begin with the primes 139, 149, 151, … whose multiples cannot balance their p-adic residue.
  * **63 excluded candidates.** These are the following candidates, whose reciprocals sum to Δ = Σ_U 1/x − 7 ≈ 0.07448 (the exclusion form, step 3 of the Method):
    327, 507, 508, 515, 524, 602, 606, 610, 611, 623, 635, 678, 682, 730, 737, 749, 779, 786, 790, 805, 822, 830, 833, 872, 876, 885, 890, 896, 904, 912, 927, 944, 948, 959, 963, 986, 1017, 1027, 1048, 1062, 1065, 1072, 1073, 1079, 1090, 1095, 1096, 1098, 1111, 1128, 1131, 1134, 1143, 1162, 1164, 1170, 1177, 1184, 1207, 1218, 1219, 1233, 1236.
* **Exact verification** (`runs/verify_witness_n7_max1243.txt`):
  * The 805 entries are distinct positive integers with maximum 1243.
  * `fractions.Fraction` gives Σ 1/x = 7 exactly.
  * The integer identity Σ_{x∈S} L/x = 7L holds for L = lcm(S), a 68-digit integer.
  * `sympy.Rational`, `verify_witness.py`, and the check modes of both C++ solvers agree.
* **Optimality.** No set with maximum ≤ 1242 has sum 7: the certificate `certificates/cert_n7_K1242.txt` is checked by `verify_cert.py`. Hence a(7) = 1243.
* **Origin.** The set was found by v1 (`./a101877 witness 7 1243`, 30 nodes; `runs/validation.txt`). v2 finds a different 807-element set in 14 nodes. Many sets with maximum 1243 exist; the file records one of them.

Re-check it with:

    python3 verify_witness.py 7 1243 --S "$(cat witnesses/witness_n7_max1243.txt)"   # exact Fraction sum
    python3 verify_cert.py certificates/cert_n7_K1242.txt                          # nothing below 1243

## Method

This section describes the earlier v1 and v2 solvers. The [proof for n = 10 and 11](exact/README.md) uses a different decomposition and records entire proof trees. Fix n and K.

**1. Integrality test.** For a prime p ≤ K, let p^E be the largest power of p that is ≤ K. For S ⊆ [1..K], the sum has v_p ≥ 0 exactly when

    res_p(S) = Σ_{x∈S, p|x} p^(E−v_p(x)) · (x/p^v_p(x))^(−1)  ≡ 0  (mod p^E).

**2. Candidates U.** A number x is removed if, for some prime p | x, no set of the remaining multiples of p that contains x has res_p ≡ 0. This is a subset-sum over residues, repeated until nothing changes. Every S with an integral sum lies in U. In particular, K cannot be the maximum when K ∉ U.

**3. Exclusion form.** Let Δ = Σ_U 1/x − n and E = U \ S. Then S has sum n exactly when two things hold:
* res_p(E) ≡ res_p(U) for every p;
* Σ_E 1/x = Δ.

If the residue condition holds, Σ_S is an integer, so Σ_E ≡ Δ (mod 1). The second condition can therefore be replaced by Σ_E < Δ + 1. In particular, every residue-fixing E has Σ_E = Δ or Σ_E ≥ Δ + 1.

**4. Lower bound (Lagrangian decomposition).** Split each ⌊2^48/x⌋ into integer weights λ[p][x], of any sign, over the primes p | x. Then, for every residue-fixing E,

    2^48 · Σ_E 1/x  ≥  Σ_p  min { Σ_{x∈T} λ[p][x] : T ⊆ multiples of p in U, res_p(T) ≡ res_p(U) }.

If the right side exceeds D_hi = Σ_U ⌈2^48/x⌉ − n·2^48 ≥ 2^48·Δ, no S exists.

Each per-prime minimum is an exact dynamic program that exploits the p-adic digit structure. A multiple with v_p(x) = v changes only the top v base-p digits of the residue, so the state at valuation level v has p^v values. The weights only affect how strong the bound is, never whether it is correct.

**5. Branch and bound.** Each node fixes some x into E or into S, and a node is closed when its bound exceeds D_hi.
* **Reduced-cost fixing:** forward and backward DP tables give every free x's bound when it is forced in or out, and any side whose bound exceeds D_hi is fixed the other way.
* **Solutions:** if all primes' optimal sets agree, their union E is residue-fixing. With Σ_E < Δ + 1 it is a solution, which is then verified exactly.
* **Branching:** otherwise the search branches on a number the primes disagree about. The two children fix that number in opposite ways, so they partition the node's search space.

**6. Exact verification of a witness.** A witness passes if every residue res_p(S) ≡ 0, computed exactly for every prime p ≤ K, and the fixed-point enclosure of Σ_S lies inside (n−1, n+1). An integer in that interval equals n. Every witness is also checked independently in Python with `fractions.Fraction`.

**7. Certificates.** When the root bound alone closes a case, `cert=FILE` writes the weights. `verify_cert.py` then re-derives U, the residues, Δ and every per-prime minimum from scratch, using a plain residue DP in numpy int64 rather than the level DP, and checks the bound.

### What v2 changes (`a101877_v2.cpp`)

The mathematics above is unchanged; v2 differs only in how the search is run.
* **Better multipliers.** A Polyak subgradient with an adaptive target: the best bound so far plus δ, with δ halved after 30 non-improving steps. v1 aimed at a fixed target above D_hi and stalled at a weaker bound. Root bound minus D_hi, v1 → v2:
  * `witness 9 8497`: −29,677,051,138 → **+4,008,227,003** (closed at the root);
  * `witness 9 8498`: −491,330,541,200 → −372,349,182,797;
  * `witness 10 22790`: −6,062,645,272 (v1, run of 2026-09-29) → **+2,087,026,847** (closed at the root).
* **In-node propagation.** After reduced-cost fixings, the node is re-probed with the same multipliers until nothing changes. The bound can only rise when options are removed. Then the multipliers are briefly re-optimised. v1 created a new node after every fixing round.
* **Root certificates** for `prove` and `witness` (`cert=FILE`).
* **Options.**
  * `threads=T`; the default `threads=1` is deterministic.
  * `largefirst=1` (branch first on elements with a prime factor > √K).
  * `maxnodes=N`, `quiet=1`.
  * `fixfile=FILE`, which restricts the search to a subproblem. It is only for experiments and is never used for proofs.

**Single-core comparison** (`bench_v1_v2.sh`, outputs in `bench/`). "Nodes" for v1 counts every re-solve after fixings; v2 counts branch-and-bound nodes.

| instance | v1 nodes / time | v2 nodes / time |
|---|---|---|
| `prove 8 3227` (proof) | 1 / 0.20 s | 1 / 0.21 s |
| `prove 9 8496` (proof) | 1 / 1.49 s | 1 / 1.43 s (margin 100× larger) |
| `witness 9 8497` (proof) | 239 / 45.3 s | 1 / 1.75 s (root certificate) |
| `witness 10 22789` (proof) | 2 / 22.6 s | 1 / 6.6 s (root certificate) |
| `witness 6 469` (find) | 19 / 0.11 s | 8 / 0.06 s |
| `witness 7 1243` (find) | 30 / 0.83 s | 14 / 0.72 s |
| `witness 8 3228` (find) | 2722 / 170.4 s | 22 / 4.1 s |
| `witness 9 8500` (find) | 3568 / 593.3 s | 144 / 60.4 s |
| `witness 9 8498` (find) | 3000 / 424.3 s, not found (node cap) | 67 / 37.4 s |

## Files

| file | contents |
|---|---|
| [`exact/run.py`](exact/run.py) | verifier and reproduction commands for the two exact terms |
| [`exact/check.cpp`](exact/check.cpp), [`exact/proofs/`](exact/proofs/) | integer verifier and compressed proof trees |
| [`exact/prove.cpp`](exact/prove.cpp), [`exact/find.cpp`](exact/find.cpp), [`exact/model.hpp`](exact/model.hpp) | proof generator, witness search and shared prime-power model |
| `a101877_v2.cpp` | v2 solver with `prove n K`, `witness n K`, `check n K list`, options as above |
| `a101877.cpp` | the earlier solver (v1): `prove`, `witness`, `count`, `check`; still used for counting |
| `a101877_dfs.cpp` | an earlier exact enumerator (depth-first over primes); cross-checks counts for n ≤ 6 |
| `verify_cert.py`, `verify_witness.py` | independent exact checkers |
| `verify_a9.py` | one-shot check of a(9) = 8498 (witness + the three certificates of the report) |
| `verify_witnesses.py` | exact check of every witness file in `witnesses/` (Fraction sum and lcm identity) |
| `verify_bounds.py` | replays the earlier v2 bounds for n = 9, 10, 11 ([output](runs/verify_bounds.txt)) |
| `noncandidates.py` | independent check that a given K cannot be the maximum (K ∉ U, step 2 of the Method) |
| `validate_v2.sh` | v2 end to end for n = 1..9 (certificate at a(n) − 1, witness at a(n)) |
| `rootsweep_v2.sh` | v2 root sweep: `witness n K` for K = K0, K0+1, …, until a root does not close |
| `a101877_a9_verified.txt` | the full report on a(9) = 8498, including the complete witness and the soundness argument for every rule |
| `find_a.sh`, `rootscan.sh`, `rootw.sh`, `validate.sh` | v1 drivers |
| `bench_v1_v2.sh`, `bench/` | the single-core comparison above |
| `witnesses/witness_n*_max*.txt` | witness sets, comma separated |
| `certificates/cert_n*_K*.txt` | lower-bound certificates (root closures); `...w.txt` have K forced into S |
| `runs/` | run logs with timestamps |
| `runs/v2_n10/`, `runs/v2_n11/` | the v2 runs for n = 10 and 11 on this branch (2026-10-05): outputs, logs, certificate checks |
| `runs/validation_v2.txt` | output of `validate_v2.sh` |
| `runs/noncandidates_n10_n11_check.txt` | `noncandidates.py` for K = 22792..22800 and 60590..60619 |
| `fast/` | the 2026-12-04 branch-and-bound solver `ef.cpp` (+ `core.h`), its tests (`fast/tests/`), `verify_witness_fractions.py`, and further witnesses (`fast/witnesses/`, one integer per line) |
| `../RESULT.md`, `../NOTES.md`, `../benchmarks.md`, `../runs/` | report, design notes, benchmarks, logs, ledgers and resource accounting of the 2026-12-04 job |

## Reproducing the earlier computations

    g++ -O2 -march=native -pthread -o a101877_v2 a101877_v2.cpp
    g++ -O2 -march=native -pthread -o a101877    a101877.cpp          # v1, for comparison / counting

    python3 verify_a9.py                                   # a(9) = 8498, all checks (about 2 s)
    ./a101877_v2 witness 9 8498                            # finds the witness (67 nodes, about 40 s)
    ./a101877_v2 check 9 8498 "$(cat witnesses/witness_n9_max8498.txt)"
    ./a101877_v2 prove 9 8496 cert=c.txt   && python3 verify_cert.py c.txt
    ./a101877_v2 witness 9 8497 cert=w.txt && python3 verify_cert.py w.txt --forced-in 8497
    ./a101877_v2 prove 8 3227 cert=c8.txt  && python3 verify_cert.py c8.txt   # a(8) > 3227
    ./a101877_v2 witness 8 3228                            # a(8) <= 3228 (22 nodes, about 4 s)
    ./validate_v2.sh                                       # v2, n = 1..9 end to end (about 1 min)
    python3 verify_witnesses.py                            # every example witness, n = 1..11 (about 2 s)
    python3 verify_bounds.py                               # earlier v2 bounds for n = 9, 10, 11
    python3 noncandidates.py $(seq 22792 22800)            # which K <= 22800 can be the maximum
    (cd fast && g++ -O3 -march=native -fopenmp -pthread -o ef ef.cpp)
    (cd fast && ./ef witness 10 22793 threads=4)           # NONE after 22 nodes (about 22 s; uncertified)
    (cd fast && ./ef witness 10 22800 threads=2 nodom=1 nocanon=1)   # a(10) <= 22800 (about 200 nodes, 1-4 min)
    (cd fast && ./ef witness 11 60619 threads=1 nodom=1)   # a(11) <= 60619 (1368 nodes, about 30 min; deterministic,
                                                           #   reproduces witness_n11_max60619.txt exactly)
    python3 verify_cert.py certificates/cert_n10_K22791.txt              # a(10) >= 22792
    ./a101877_v2 witness 10 22820                          # a(10) <= 22820 (860 nodes, about 22 min)
    ./a101877_v2 witness 10 22792                          # NONE after 643 nodes (about 10 min)
    ./rootsweep_v2.sh 11 60580 out11                       # n = 11 root closures up to K = 60589
    python3 noncandidates.py 60584 60586 60589             # these K cannot be the maximum
    ./validate.sh                                          # v1, n = 1..8 end to end
    ./bench_v1_v2.sh v2 ; ./bench_v1_v2.sh v1_short        # comparison table

Requirements: g++ (C++17), and Python 3 with numpy (`verify_cert.py`); sympy is only needed for an optional third sum check.
