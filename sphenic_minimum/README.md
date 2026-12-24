# Sphenic reciprocal sums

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
