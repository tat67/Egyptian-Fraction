# Exhaustive semiprime search at budgets 47 and 48

The upstream code, two archived core lists and solution files are from
https://github.com/tat67/Egyptian-Fraction/tree/e7d2e000c493431a11809c5bae9f94bcc5c0a3b1 .
The two files arch47.gz and arch48.gz correspond to cores47.txt.gz and cores48.txt.gz. The smaller file cores48_two_bb.txt is from validation48/.

## Reproduction

Run bash reproduce.sh in a fresh copy of this directory. This overwrites the local logs and recomputes both searches. Use Linux with Bash, GNU sort, gzip, a C++17 compiler with __int128, UBSan and GMP development libraries, and Python 3.10+ with SymPy. Allow about 2 GB of working disk space. Do not use Python -O or define NDEBUG. Commands and toolchain versions for this run are in environment.txt and reproduce.sh.

The enumeration uses fast.cpp, produced by applying speed.patch and log.patch to semiprime48.cpp. The low-prime table handles 4 primes instead of 8 and the threads split at 59 instead of 43. All mathematical cutoffs are unchanged. The other patch corrects decimal reporting and returns failure for unresolved runs. Both searches start from the root with no input dumps. Node counts and elapsed times depend on the settings and machine. During the recorded run, some checking tasks shared the CPUs.

## Checks

- verify.py checks the newly computed denominators, unique factor pairs, local congruences, exact rational sums and equality to the source lists. answers48.txt also includes the shorter solutions. Each row is sorted and solutions are ordered by length and then lexicographically.
- compare.sh normalizes the order of the denominators within each core, keeps the residue header, sorts with LC_ALL=C and compares the files byte for byte. Duplicates are checked separately. The archived .gz files plus the matching SHA-256 digests allow the large regenerated dumps to be omitted.
- shapes.cpp independently derives all small residues from the missing sum and enumerates shapes by increasing indices with excess multiplicity. Bounds are rounded upwards in units of 1/D, with D the product of primes up to 73. If the gap is negative the shape fails. For a gap of at least K there are at most K rounding errors strictly below one unit each. All other cases are resolved by exact GMP rationals. An assertion stops the check if any case has more than two large-large edges. -1 denotes a solution using the core alone.
- restore.py uses subset factorization and increasing choices of star centres. For a remaining single large-large edge P Q with P<Q, z the remaining numerator over D and w the sum of remaining multiplicities times D/q, it suffices to try P <= (w+D/79)/z. Given the leaves of P contributing a=sum(D/q), Q=((w-a)P+D)/(zP-a) is forced. This avoids the original divisor equation. For the two-edge cases two_check.py uses increasing vertex order and a star finish. An unexpected completion raises an assertion.
- The alternate completion uses the fresh 47 dump and the archived 48 dump. The latter is compared in full to the fresh 48 dump. All completion checks depend on coverage of the core enumeration. Matching executions are computational evidence, not a kernel-checked proof of exhaustiveness.
