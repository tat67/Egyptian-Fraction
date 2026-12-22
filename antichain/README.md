# Antichain Egyptian fractions: `1 = Σ 1/n` with no element dividing another

**Problem (Q1).** Find the smallest size of a finite set `T` of integers `≥ 2` with

    Σ_{n∈T} 1/n = 1      and      m ∤ n for all distinct m, n ∈ T.

(`T = {1}` satisfies the literal statement trivially; as in the problem's own bounds, `1 ∉ T` is understood.)
Known before this work: a 44-element example (upper bound 44) and the lower bound 42.

**Result: the minimum is 43.** Summary and proof structure: [`RESULT.md`](RESULT.md); proofs of every pruning rule,
design notes and the working log: [`NOTES.md`](NOTES.md); benchmarks: [`runs/benchmarks.md`](runs/benchmarks.md).

## Status

| | |
|---|---|
| **Upper bound** | **43.** Explicit 43-element sets are in [`solutions_min.txt`](solutions_min.txt) (42,148 sets; the first twelve found are in `solutions43.txt`); each is verified exactly by three independent programs. |
| **Lower bound** | **43.** No set with at most 42 elements exists: `K ≤ 37` by a value bound, `K = 38..42` by exhaustive searches over all shapes (table in `RESULT.md`). The lower bound 42 of the problem statement is re-proved, not assumed. |
| **Hence** | **the minimum is 43.** |
| All 43-element solutions | Proved: a 43-element solution has 2, 3, 4 or 5 elements `> 1140` (none with `≤ 1`, none with `≥ 6`). The complete list for these four shapes is **open** (`RESULT.md` §5); `solutions_min.txt` lists the 42,148 solutions known (40,046 from an external list; 17 + 2,096 found here, 11 of the 17 also in the external list); the true number is at least that and unknown, and the list should not be expected to be complete. |

One of the sets:

    T43 = { 6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 46, 51, 55, 57, 58, 62, 65, 69, 74, 77, 82, 85, 86,
            87, 91, 93, 95, 106, 111, 115, 118, 122, 129, 133, 155, 159, 183,
            578495, 869159, 47071321, 180891067 }

with `578495 = 5·37·53·59`, `869159 = 17·29·41·43`, `47071321 = 11·29·41·59·61`, `180891067 = 7·17·23·29·43·53`; the first 39 elements
are squarefree semiprimes, the last four are products of several primes that repair the `p`-adic defects of the first 39.

Verification (exact arithmetic, three independent programs):

    python3 verify_antichain.py solutions_min.txt 43 -q            # Python fractions
    g++ -O2 -o verify_antichain verify_antichain.cpp && ./verify_antichain solutions_min.txt 43 -q   # lcm, integers of any size
    g++ -O2 -o verify_crt verify_crt.cpp && ./verify_crt solutions_min.txt 43                        # modulo many 61-bit primes

All check, for every listed set (no floating point; controls: `tests/verifier_gate.py`): the elements are distinct and `≥ 2`, no element divides another, and the
reciprocal sum equals `1` exactly.

## How the 43-element sets were found (`plain_search.cpp`)

Write `T = C ∪ F`: `C` consists of `43 − 4 = 39` squarefree semiprimes with reciprocal sum just below 1, and `F` of
four "fixers". Let `r = 1 − Σ_C 1/n = a/D` in lowest terms. If every fixer `n` divides `D`, then with `c = D/n`

    Σ_{n∈F} 1/n = r     ⇔     Σ c = a,   c | D.

So the fixers are four divisors of `D` with sum `a`; the largest is at least `a/4`, the next at least a third of the
rest, and so on. `plain_search.cpp` enumerates all cores (primes `≤ B`, reciprocal sum in `[1 − 1/W, 1)`), and for
each core all such divisor sets whose prime sets are independent in the graph of `C` (no element of `C` divides a
fixer) and not nested. It uses 128-bit integers only.

    g++ -O2 -pthread -o plain_search plain_search.cpp
    ./plain_search 61 43 4 600 4      # 498,825 cores, about 11 minutes on 4 threads: the twelve sets of solutions43.txt
    ./plain_search 47 44 5 400 4      # sanity run: 60 different 44-element sets in 4 seconds

Wider runs (`NOTES.md` §9; `run_plain.sh` runs one checkpointed slice per call): with primes up to 101 and residue
`r ≤ 1/3000` there are exactly 17 such sets (the twelve and five new ones, largest prime 67, 71, 79, 83, 97); with five
fixers (38 + 5) there is none. Cores whose denominator `D` has about 20 primes have 10^5 admissible fixers and are too
heavy for the simple solver; they are solved by an exact meet-in-the-middle solver (`MITM=k` / `HYBRID=w`: top terms in
a hash table, bottom pairs joined on the residue of their sum modulo 1009; gate `tests/mitm_gate.sh`).

    HYBRID=20000000 ./run_plain.sh ps83_J4_w3000 48 83 43 4 3000        # repeat until "all slices done"
    NEWP=83 HYBRID=20000000 ./run_plain.sh ps97_J4_w3000_new 12 97 43 4 3000

## Exhaustive searches for 42 elements (`complete_search.cpp`)

### Reduction

Let `T` be a 42-element antichain with `Σ 1/n = 1` (`1 ∉ T`). Fix `L = 1140`.

1. **No prime powers.** If `p^k ∈ T`, every other multiple of `p^k` is excluded, so `1/p^k` is the only term with
   `v_p = −k` and `v_p(Σ) = −k < 0`. So every element has at least two prime factors.
2. **Split by size.** `T = M ∪ R`, where `M` consists of the elements `≤ L` and `R` of the `J` elements `> L`.
   `M = X ∪ M'`: `M'` consists of squarefree semiprimes, and `X` of the other elements (neither prime powers nor squarefree semiprimes).
   No semiprime dividing an element of `X` can be in `M'`.
3. **Value bound.** `Σ_X + (largest |M'| reciprocals of semiprimes ≤ L not dividing an element of X) + Σ_{i=1..J} 1/(L+i) ≥ 1`.
   `xsets.py` enumerates every admissible `X` for given `J` (integer upper bounds rounded up, so no set is lost):

   | `J` | admissible `X` (besides `X = ∅`) |
   |---:|---|
   | ≥ 5 | none, and `X = ∅` fails too: **impossible** (the bound decreases in `J`) |
   | 4 | 9 sets: `{4q}` for `q = 53, 59, …, 89` |
   | 3 | 1,421 sets (123 single elements, 1,298 pairs) |
   | 2 | 88,998 sets (sizes 1–4) |
   | 1, 0 | more than 1.1 million each (not enumerated: these two shapes are treated by `padic_search.cpp`, which works on the full universe and needs no list of sets `X`; see below) |

### The search

For given `J` and `X`, `complete_search.cpp L K J` enumerates every set `M'` of `K − J − |X|` semiprimes `≤ L`, avoiding the divisors of `X`,
with `1 − J/(L+1) ≤ Σ_M < 1`, and finds **all** completions `R` (any `J` integers `> L`; no assumption on their form).
Everything is exact integer arithmetic (128/256-bit); the only rounding is directed rounding of the pruning bounds.

1. **Classical bound.** If `n_1 < … < n_j` and `Σ 1/n_i = ρ`, then `1/ρ < n_1 ≤ j/ρ`. Used for the first `J − 2` elements of `R`.
2. **Two-term structure.** For `1/y + 1/z = a/D` in lowest terms with `y ≤ z`: there are `w | D` and `y' | w` with
   `gcd(y', D/w) = 1`, `a | y' + D/w`, and `y = h·w`, `z = h·(D/w)·(w/y')`, `h = (y' + D/w)/a`. Consequences used by the program:
   * `z ≥ a/2` (two-term lemma). The admissible `y` form an initial segment, so testing `y_0 = ⌊D/a⌋ + 1` rejects almost every candidate in O(1);
   * `a·y − D = w·y' ≤ gcd(y, D)²`. With `ρ = a·y_0 − D`, the value `y = y_0` works iff `ρ | D·y_0`,
     and a value `y > y_0` needs a divisor `w > √a` of `D` with `w | y`.
3. **Clique rule.** Every prime of the remaining denominator divides a remaining element, and two primes `p, q` with
   `p·q ∈ M` cannot divide the same element. So more pairwise adjacent primes than remaining elements is impossible.
   Exactly as many forces each remaining element to be `≡ q·t (mod q²)` for one clique prime `q`.

Validation: on the cores of the known 43-element sets the program (`K = 43, J = 4`) returns exactly the known completions
and no others, with and without the clique rule. `resolve_two.py` (Python big integers) re-solves every boundary case
and recovers all twelve known solutions from their first 41 elements.

### Results (`K = 42`, `L = 1140`)

| shape | `X` | main sets checked exactly | result |
|---|---|---:|---|
| `J ≥ 5` (`≤ 37` elements `≤ 1140`) | all | — | **impossible** (value bound) |
| 38 + 4 | `∅` | 10,611 | **no solution** ([`runs/run42_J4_L1140.txt`](runs/run42_J4_L1140.txt)); the 4 capped sub-cases were re-run with a larger cap and the last boundary instance was solved exactly ([`runs/run42_J4_subcases.txt`](runs/run42_J4_subcases.txt)) |
| 38 + 4 | 9 sets | 40 | **no solution** ([`runs/run42_J4_X.txt`](runs/run42_J4_X.txt)) |
| 39 + 3 | `∅` | 23,315,868 | **no solution**, nothing unresolved ([`runs/run42_J3_L1140.txt`](runs/run42_J3_L1140.txt)) |
| 39 + 3 | 1,421 sets | 2,777,425 | **no solution** ([`runs/run42_J3_X.txt`](runs/run42_J3_X.txt)) |
| 40 + 2 | `∅` | 987,428,295 | **no solution** ([`runs/run42_J2_L1140.txt`](runs/run42_J2_L1140.txt)); 1,466 sets with a denominator above `2^120` were re-run with the 256-bit path |
| 40 + 2 | 88,998 sets | 1,069,645,282 | **no solution** ([`runs/run42_J2_X.txt`](runs/run42_J2_X.txt)); 81 wide cases re-run in 256 bits and cross-checked with `resolve_two.py` |
| 41 + 1 | all (non-semiprime elements included) | — | **no solution**: `padic_search` (below), two independent complete runs ([`runs/k42_J1.log`](runs/k42_J1.log), [`runs/k42_J1_rootlist.log`](runs/k42_J1_rootlist.log)) |
| 42 + 0 | all (non-semiprime elements included) | — | **no solution**: `padic_search` ([`runs/k42_J0.log`](runs/k42_J0.log) and two variants without the loss bound) |

"Main sets checked exactly" counts the sets `M` in the value window that pass the small-prime test (at most `J` pairwise adjacent unsatisfied primes among 2, 3, 5, 7, 11, 13); for each of them `1 − Σ_M` is computed exactly and all completions are searched.

Run time: 38+4 13 min (4 threads), 39+3 16 min (3 threads), 40+2 21 min (3 threads), 40+2 with `X` 30 min (4 threads).

## The two remaining shapes and the lower bound (`padic_search.cpp`)

The shapes 41 + 1 and 42 + 0 (and all shapes with at most one large element for `K = 38..43`) are searched by a second
engine, `padic_search.cpp`: a depth-first search over the main elements grouped by their largest prime, with exact
`q`-adic states, value bounds, and a residue-aware loss bound; for one large element `n`, the admissible `n` are either
listed inside the search (M-first) or enumerated completely at the root (`--rootlist`). All rules are proved in
`NOTES.md` §2 and validated by the gates of `tests/run_gates.sh` (`runs/gates.log`).

    g++ -O3 -march=native -pthread -o padic_search padic_search.cpp
    ./run_chunk.sh k42_J1 520 1140 42 1 --threads 4 --budget 10                 # 41 + 1: 264 s, no solution
    ./run_chunk.sh k42_J1_rootlist 520 1140 42 1 --rootlist --threads 4 --budget 10   # same shape, root-list mode: 87 s
    ./run_chunk.sh k42_J0 520 1140 42 0 --threads 4 --budget 10                 # 42 + 0: no solution
    ./run_chunk.sh k43_J1_rootlist 520 1140 43 1 --rootlist --threads 4 --budget 10   # K = 43, 42 + 1: 11 chunks, no solution

| `K` | shapes | result |
|---|---|---|
| ≤ 37 | all | impossible (value bound, `runs/ubtable.log`) |
| 38..41 | `J ≤ 1`: `padic_search`; `J ≥ 2`: value bound or `complete_search` (`runs/run40_*`, `runs/run41_*`) | no solution |
| 42 | `J ≥ 5`: value bound; `J = 2, 3, 4`: `complete_search` (table above); `J = 0, 1`: `padic_search` | **no solution** |
| 43 | `J ≥ 6`: value bound; `J = 0, 1`: `padic_search` | no solution with these shapes |
| 43 | `J = 2, 3, 4, 5` | solutions exist for each of the four shapes; complete enumeration open |

## What is not covered

* **The complete list of 43-element solutions.** Only the shapes with at most one, or at least six, elements `> 1140`
  are settled (no solution). For 2..5 large elements no feasible exact method was found (`NOTES.md` §8).
* The shapes with `J ≥ 2` for `K ≤ 42` rest on `complete_search.cpp` alone (no second independent program).

## Files

| file | content |
|---|---|
| `RESULT.md` | the result, proof structure, reproduction commands, what is still assumed |
| `NOTES.md` | lemmas, design notes and proofs of every pruning rule, gates, decisions, working log |
| `solutions_min.txt` | all known 43-element solutions (one per line, elements ascending, lines sorted) |
| `solutions43.txt` | the first twelve 43-element antichains with reciprocal sum 1 (one per line) |
| `padic_search.cpp` | exact prime-by-prime engine for shapes with at most one large element (`J ∈ {0, 1}`) |
| `run_chunk.sh`, `tests/` | checkpointed chunk runner; gate suite (`tests/run_gates.sh`: brute force, 48-term list, planted solutions, mutation tests) |
| `verify_antichain.py`, `verify_antichain.cpp`, `verify_crt.cpp` | independent exact verifiers (gate: `tests/verifier_gate.py`); `tests/classify_solutions.py` tabulates the shapes of the listed solutions |
| `plain_search.cpp`, `run_plain.sh` | constructive search (found the 43-element sets) and its checkpointed slice runner; `tests/mitm_gate.sh` is the gate of its exact fixer solver, `tests/sol_to_sets.py` builds `runs/solutions_plain_search.txt` (17 sets) from the run outputs |
| `more_search.py`, `mitm2.cpp`, `reseed.py`, `reseed_loop.sh`, `parts_gen.py`, `parts_neighbors.py` | search for more 43-element solutions (NOTES §11): structured completion of one small part with an exact C++ two-term step (`libmitm2.so`); siblings of known solutions; generators of new small parts. Gate `tests/more_search_gate.sh`; the 2,096 new sets are in `runs/solutions_more_search.txt` |
| `complete_search.cpp` | exhaustive search over `M ∪ R` shapes with arbitrary `R`, optional non-semiprime set `X` (`XFILE`) |
| `xsets.py` | enumeration of the admissible non-semiprime sets `X` |
| `resolve_two.py` | exact big-integer solver for two-term boundary cases |
| `runs/` | logs, checkpoints and outputs of all runs; `benchmarks.md`, `progress.log`, `gates.log`; `xsets_K_J.txt(.gz)` are the `X` lists used |
