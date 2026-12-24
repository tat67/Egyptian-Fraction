# Sphenic reciprocal sums

**4599 ≤ |T|min ≤ 4628.** The exact minimum remains open. [Download the 4628 denominators](sphenic_solution_4628.txt) as a single line. The same set is stored as a SET record in best.txt. The collection in sphenic_examples.txt contains two distinct sets of size 4628 and seven of size 4629. These files were reconstructed after the earlier workspace became unavailable.

The objective is to minimize the size of a nonempty finite set of products of three distinct primes whose reciprocals sum to an integer.

Run the following from this directory with Python 3.9+ and GNU C++17.

```sh
python3 verify.py
g++ -std=c++17 -O3 -ftrapv bound.cpp -o /tmp/bound
/tmp/bound
```

Each SET record gives a count followed by the sorted denominators. The verifier checks distinctness, factorization by trial division and equality to one after multiplication by the least common multiple. The lower bound applies to every positive integral sum. See [the proof](proof.md).

The search is heuristic. To generate candidates from the saved shared denominators, run

```sh
g++ -std=c++17 -O3 repair.cpp -o /tmp/repair
g++ -std=c++17 -O3 meet.cpp -o /tmp/meet
/tmp/repair 24719 < sh1.txt > /tmp/terms
python3 complete.py sh1.txt 24719 12 4629 240000 12 /tmp/meet < /tmp/terms
python3 verify.py *.set
```

The first program solves residue constraints at primes above 113 and emits alternatives. The second combines small-prime corrections with a bounded meet-in-the-middle search. Failure to find a solution has no lower-bound implication.

## Reproducing the two 4628-term examples

The beam search requires GNU C++17 with GMP development headers and several GB of available RAM. The small standalone verifier needs only Python. From this directory, run

```sh
g++ -std=c++17 -O3 repair.cpp -o /tmp/repair
g++ -std=c++17 -O3 fast.cpp -lgmpxx -lgmp -o /tmp/fast
/tmp/repair 24450 < sh1.txt > /tmp/terms
python3 beam.py sh1.txt 24450 9 4628 8500000 2 /tmp/fast < /tmp/terms
cmp best.txt sh1.txt.4628.9.2.set
/tmp/repair 24600 < sh1.txt > /tmp/terms
python3 beam.py sh1.txt 24600 9 4628 14000000 5 /tmp/fast < /tmp/terms
python3 verify.py sh1.txt.4628.9.*.set
```

The numbers 2 and 5 select the saved elimination orders. Starting from the shared denominators and a minimum-cost light completion at each large prime, the Python driver expresses the residual over the product of the primes through 113. It groups changes by the first prime in the order dividing their reduced denominator. At each step the C++ program matches that prime's residue and retains a bounded number of low-cost candidates. After the last step it matches the remaining numerator exactly. Ties in pruning may vary by C++ library. Each returned set is checked again in Python.
