# Computer-assisted proofs of the exact values of a(10) and a(11) in OEIS A101877

The values are **22795** and **60593**. Each upper bound comes from an exact reciprocal sum. Each lower bound excludes every subset of the entire preceding interval. The two arguments are independent.

| Target | First witness | Alternate witness | Excluded interval | Certificate |
|---:|---:|---:|---:|---:|
| 10 | [16,346 terms](../witnesses/witness_n10_max22795.txt) | [16,332 terms](reconstructed/witness_n10_max22795.txt) | 1 through 22794 | [3.7 MiB](proofs/a10-22794.ae2.xz) |
| 11 | [44,480 terms](../witnesses/witness_n11_max60593.txt) | [44,422 terms](reconstructed/witness_n11_max60593.txt) | 1 through 60592 | [17.4 MiB](proofs/a11-60592.ae2.xz) |

## Reproduce the results

Run the examples below **from `a101877/`**. [`exact/run.py`](run.py) also works from other directories. Use Python 3.9+ and GCC with C++17 support. The generator uses `__int128`. No additional Python packages are needed. Set `CXX` to select another compatible compiler.

```sh
python3 exact/run.py                           # verify the supplied evidence
python3 exact/run.py 11                        # just the second term
python3 exact/run.py --upper-only              # Python only
python3 exact/run.py --reconstruct             # also compare regenerated witnesses byte for byte
python3 exact/run.py --rebuild --search        # generate new trees and search for witnesses
python3 exact/test.py                          # positive and negative controls
```

The runner builds in a temporary directory. It checks the [SHA-256 hashes](proofs/SHA256SUMS) of the supplied archives before unpacking. The mathematics is checked on the uncompressed streams. To inspect that step alone, use the following commands.

```sh
g++ -std=c++17 -O3 -march=native exact/check.cpp -o /tmp/a101877-check
(cd exact/proofs && sha256sum -c SHA256SUMS)
xz -dc exact/proofs/a10-22794.ae2.xz | /tmp/a101877-check 10
xz -dc exact/proofs/a11-60592.ae2.xz | /tmp/a101877-check 11
```

[`check.cpp`](check.cpp) has no dependency on any search code. Its only floating-point calculation reports elapsed time. The generator and finder use floating-point heuristics, so a different compiler or CPU can change the generated tree or the outcome of a witness search. A new tree needs its own successful check. The stored trees and the four explicit witnesses suffice to verify the results.

## Why the lower bounds hold

### 1. Work with omitted denominators

Let $K$ be 22794 or 60592. Write $E=\{1,\ldots,K\}\setminus S$ for the omitted denominators. An omitted term has bit 1 and a retained term has bit 0. Use integer weights

$$
T=K\,2^{40},\qquad w_x=\lfloor T/x\rfloor,\qquad
D=K+\sum_{x=1}^K w_x-nT.
$$

If the retained sum is $n$, then

$$
w(E)=D-K+\sum_{x\in S}(T/x-w_x),\qquad D-K\le w(E)\le D.
$$

Here $w(E)$ is the sum of the weights in $E$. Each discarded fraction is less than one. The interval therefore includes every exact solution. Enlarging the permitted set this way is safe for an impossibility proof.

### 2. Keep only the large prime-power conditions

Choose $B=29$ for $n=10$ and $B=39$ for $n=11$. For a prime $p\le K$, let $M=p^a$ and $L_p=p^b$ be the largest powers at most $K$ and $B$, respectively. The exponent $b$ may be zero. Set $R=M/L_p$. For $x=p^v u$ with $p\nmid u$, use

$$
r_p(x)=(M/p^v)\,u^{-1}\pmod R.
$$

Skip $R=1$. Multiplication of the retained sum by $M$ makes every denominator invertible modulo $R$ after cancellation of its $p$-part. The right side $nM$ vanishes modulo $R$. Thus the omitted residues must add to the residue of the whole interval. A term with $v\le b$ contributes zero.

For $p>7129$ and $\lfloor K/p\rfloor\le9$, all multiples of $p$ must be omitted. Otherwise multiplying by $p$ would require a nonempty subset of $1,1/2,\ldots,1/9$ to sum to zero modulo $p$. Multiplication by 2520 gives an integer between 1 and $2520H_9=7129$. These forced weights are subtracted from $D$ and their terms removed. Denote the remaining budget by $D'$.

A nonzero contribution requires $p^v>B$. Three such powers of distinct primes have product at least $(B+1)^3>K$. Every remaining denominator is therefore in one of three classes.

* **Private** terms contribute to a single prime. A residue dynamic program handles them locally.
* **Shared** terms contribute to two primes. These are the only binary decisions needed in the proof tree.
* **Other** terms contribute to no prime under this cutoff. The final sum test handles them.

For each prime and each possible shared residue $r$, let $F_p(r)$ be the minimum weight of a subset of private terms that supplies the remaining required residue. The verifier starts with cost zero at residue zero and infinity elsewhere. For each private term with residue $a$ and weight $w$ it builds a new row

$$
U_{\rm new}(z)=\min\bigl(U(z),w+U((z-a)\bmod R)\bigr).
$$

The verifier computes all $R$ states. The generator in [`model.hpp`](model.hpp) drops base-$p$ digits as soon as later terms cannot affect them. After computing private costs, the verifier divides the shared coefficients and modulus by their common gcd, retaining exactly the reachable residue subgroup. This is the `stride` in `Prime::init`.

### 3. Prove each cut and forced decision

First reserve $I=\sum F_p(0)$ over primes with no shared terms. Use the coarser budget $\lfloor(D'-I)/Q\rfloor$ with $Q=2^{20}$. Round each remaining private minimum and each shared weight down separately by the same factor. This gives a necessary condition, since the sum of floors is at most the floor of the sum. An already fixed omission is charged once and enters both corresponding residues.

For each free shared term give its two endpoints signed integer charges $\lambda$ and $\lfloor w_x/Q\rfloor-\lambda$. At each prime independently choose the least expensive local assignment of its free bits, including the rounded private minimum. The sum of these minima, plus fixed charges, is a lower bound. Indeed every globally consistent assignment is available locally and pays exactly the rounded shared cost on each omitted term. Independent choices can only decrease that minimum. **Any** prices are valid for this argument.

Let $s$ be the budget minus that lower bound. A negative $s$ closes the node. Otherwise compute how much the two endpoint minima would increase if one shared bit were fixed to a particular value. If the two increases add to more than $s$, that value is impossible. If both values are impossible, close the node. Multiple deductions made from the same bound are simultaneously valid.

The implementation computes all these conditional minima with a forward and a backward pass. For a prime with fixed shared residue $r_0$, initialize $A_0(z)=\lfloor F_p(r_0+z)/Q\rfloor$. An edge of residue $a$ and charge $c$ updates the row by

$$
A_{j+1}(z)=\min\bigl(A_j(z),c+A_j(z+a)\bigr).
$$

All arguments here are cyclic. Combining the prefix with the minimum cost of each exact suffix residue gives both conditional minima for that edge. This avoids a new dynamic program for every bit. The checker verifies that the smaller of the two conditional minima agrees with the unconditional optimum.

When a bound leaves an undecided bit, the proof can branch on that bit. Both children must be certified. Recursion therefore covers the entire initial set of assignments.

### 4. Exhaust the remaining sums

Once every shared bit is fixed, return to the original weight scale. Let $d$ be $D'$ minus the weight of the omitted shared terms and all the unrounded private minima. A negative $d$ closes that assignment.

For each prime, enumerate the distinct possible private cost increases $e$ above its minimum, up to $d$. Backtracking uses the full residue tables to skip a prefix only if its cheapest completion exceeds the limit. For efficiency one pass per prime serves all remaining assignments, with the largest needed limit for each residue. Each assignment may choose at most one increase per prime. Each denominator with no residue condition can independently contribute either zero or its full weight.

For a prime with $m_p$ private terms the verifier may replace any increase $0<e\le m_p$ by zero. These terms are disjoint across primes, so this loses at most $K$ units overall. The initial reciprocal rounding allows at most another $K$ units. Consequently any solution would leave some enumerated sum $v$ with

$$
0\le d-v\le 2K.
$$

The checker stops with **failure** if it ever enters that interval. It tests the zero choice and every affordable combination of positive increases, including the independent single terms. Sorting permits it to stop as soon as all further choices exceed the remaining budget. Both certificates pass, so the necessary interval is empty in every case.

## What the certificates contain

The decompressed stream starts with ASCII `AE2` and the cap as an unsigned base-128 integer, least significant group first. Each byte carries seven data bits and a continuation bit. The verifier fixes the cap and cutoff from the command-line target. Edges are indexed from zero in increasing denominator order. Prices start at zero.

| Record | Meaning and required check |
|---|---|
| `P` | Read one price delta per free edge, recompute the bound and apply every provable fixing. At least one fixing or a contradiction is required. |
| `C` | Read the same price data. The recomputed lower bound must strictly exceed the budget. |
| `B` | Read the index of a free edge, then certify its omission child and its retention child in that order. Both inherit the same parent prices. |
| `E` | End a fully assigned case. Recompute the fine-scale budget and run the residual test if needed. |

For a price field $z$, the signed change is $z/2$ for even $z$ and $-(z+1)/2$ for odd $z$. Multiply that change by 512 and add it to the smaller-prime endpoint price. The other price is determined by the cost split. This convention saves space and preserves the rounded cost exactly. The stream stores no asserted lower bounds, forced-bit lists or residual answers. Extra data and missing subtrees are rejected.

All cost calculations in the verifier use signed 64-bit integers. For these caps $nT$ and $TH_K$ are each less than $2^{60}$. A private block is contained in the multiples of some $u>B$, so its full cost is at most $(T/u)H_{\lfloor K/u\rfloor}<2^{55}$. The checker bounds the absolute first-endpoint price by $2^{31}$. At most 9,271 shared edges contribute to a block and each endpoint charge has magnitude less than $2^{32}$. These bounds also keep unreachable states, marked with $2^{59}$, separated from reachable costs throughout the local dynamic programs.

## Finding the two upper bounds

[`find.cpp`](find.cpp) uses the same decomposition with cutoffs 32 and 39 at the **upper** caps. Sum-product belief propagation estimates the probability of omitting each shared term. The search fixes high-confidence bits and updates the remaining probabilities. The tuned restart indices are 26 and 89. They were selected during the initial exploration. The replay files [`shared-10.txt`](shared-10.txt) and [`shared-11.txt`](shared-11.txt) store just the 64 and 133 omitted shared denominators. Every other shared term is retained.

After those decisions, choose one cheapest private completion per prime. All retained sums satisfying the large prime-power conditions have reduced denominator dividing $L=\operatorname{lcm}(1,\ldots,B)$. Indeed the residue at each prime cancels every power above the one in $L$. The gap to $n$ and the changes from alternative local completions therefore lie on the lattice $1/L$. The finder recovers those integer units by rounding reciprocal sums at scale $2^{80}$, with $4KL<2^{80}$ guarding that rounding. A meet-in-the-middle search joins two groups of affordable changes to reach the target. Caps on those searches affect only the ability to find an example.

The initial search and the reproducible version can choose different completions. For **each** resulting list, [`run.py`](run.py) checks strict order, positivity, the maximum, and the exact sum using `fractions.Fraction`. It also checks the integer equality

$$
\sum_{x\in S}\frac{A}{x}=nA,\qquad A=\operatorname{lcm}\{x\mid x\in S\}.
$$

The two examples for 10 each give an 864-digit $A$. Both examples for 11 give a 2,069-digit $A$.

## How the search saves work

[`prove.cpp`](prove.cpp) initializes prices with a subgradient method. It redistributes conditional costs between endpoints, then uses a quadratic penalty and pairwise Frank–Wolfe updates on a growing set of local minimizers. Only selected prices change during these passes. The other free choices are folded into their local tables. The generator chooses a branch using estimated bit frequencies and correlations. The verifier needs none of these heuristics.

| Supplied tree | n = 10 | n = 11 |
|---|---:|---:|
| Original denominator cap | 22,794 | 60,592 |
| Shared bits | 3,124 | 9,271 |
| Binary splits | 4,280 | 4,134 |
| Price records | 14,864 | 22,072 |
| Closed by bound or contradiction | 3,324 | 4,131 |
| Fully assigned cases | 957 | 4 |
| Cases with nonnegative fine-scale budget | 941 | 4 |
| Partial sums visited, including zero | 24,000 | 11,098 |

The number of closed nodes plus the number of fully assigned cases equals the number of splits plus one in each tree. The [tests](test.py) compare local conditional costs with exhaustive enumeration on small sets of free bits, follow known feasible assignments for $n=7,\ldots,11$, and check rejection of invalid evidence. See [`controls.cpp`](controls.cpp) and the [test log](../runs/exact-tests.txt). Both streams also passed a [replay with GCC runtime checks](../runs/exact-sanitizers.txt) for signed overflow, invalid shifts, bounds errors and integer division by zero.

## Measured time and data size

A single-threaded run on an Intel Xeon Platinum 8573C with GCC 14.2.0 and Python 3.12.14 gave the following wall times. The commands compile with `-O3 -march=native`. Only the two heuristic generators use `-ffast-math`.

| Operation | n = 10 | n = 11 |
|---|---:|---:|
| Reconstruct alternate witness from saved choices | 0.054 s | 0.192 s |
| Search using the tuned restart | 0.317 s | 1.442 s |
| Generate lower-bound proof | 17.718 s | 145.787 s |
| Check the newly generated proof | 2.951 s | 19.549 s |
| Check the supplied proof in a separate run | 2.817 s | 26.869 s |

* [Rebuild log](../runs/exact-rebuild.txt) · `python3 exact/run.py --rebuild --reconstruct --search` took **202.678 s** including compilation, reconstruction, searches and checks.
* [Replay log](../runs/exact-replay.txt) · `python3 exact/run.py` took **35.779 s** including compilation, unpacking and all four witness checks.

These timings measure the finished programs. Development and parameter selection are excluded. For context, the [earlier report](../../RESULT.md) recorded 14.8 CPU-hours for the exclusion at 22794 and left 60592 undecided. Hardware, search scope and timing conventions differ.

### Compact witness inputs

The data needed by the finder can be sent as decimal strings. [`compact.py`](compact.py) starts at the maximum and encodes the omitted shared denominators in descending order by their gaps. Read three digits at a time. Subtract each group from the current value. A group of 999 continues the same gap, and any other group emits a denominator. Leading zeros matter.

```sh
digits=$(python3 exact/compact.py 11)
python3 exact/compact.py 11 "$digits" | cmp - exact/shared-11.txt
```

| Data measured with `o200k_base` | n = 10 | n = 11 | Total |
|---|---:|---:|---:|
| Full reconstructed witness files | 47,997 | 132,267 | 180,264 |
| Shared omission files | 192 | 399 | 591 |
| Decimal gap strings | 66 | 144 | **210** |

These counts measure only the witness data. They exclude the generator, certificates, commands and conversation. File counts include the final newline. The eight C++ and Python source files in this directory, including tests and the header, total 21,701 tokens when encoded individually. The strings are 198 and 432 digits without line terminators. With `o200k_base` a run of digits takes one token per three digits, rounding up. To repeat the measurement with the optional `tiktoken` package, run the following from `a101877/`.

```python
from pathlib import Path
import subprocess
import sys
import tiktoken

encoder = tiktoken.get_encoding("o200k_base")
for n in (10, 11):
    full = next(Path("exact/reconstructed").glob(f"witness_n{n}_*.txt")).read_text()
    shared = Path(f"exact/shared-{n}.txt").read_text()
    packed = subprocess.check_output(
        [sys.executable, "exact/compact.py", str(n)], text=True
    ).strip()
    print(n, [len(encoder.encode(s)) for s in (full, shared, packed)])
sources = [p for p in Path("exact").iterdir() if p.suffix in {".cpp", ".hpp", ".py"}]
print(sum(len(encoder.encode(p.read_text())) for p in sources))
```
