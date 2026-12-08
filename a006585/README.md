# A006585 — 1 as a sum of n distinct unit fractions

[OEIS A006585](https://oeis.org/A006585): a(n) is the number of solutions of

    1 = 1/x_1 + 1/x_2 + ... + 1/x_n,      0 < x_1 < x_2 < ... < x_n   (integers).

This directory contains an exact, exhaustive, parallel and checkpointed enumerator
(`a006585.cpp`), an independent brute-force checker (`brute.py`), and the tools used to
estimate the cost of the open term a(9).

**a(9) has not been computed here.** Nothing in this directory states or guesses a value for
it. What is here: a(1)..a(8) reproduced, and a measured cost estimate for a(9).

## Results

Machine for all timings: cloud VM, 4 vCPUs (Intel Xeon @ 2.10 GHz, one thread per core,
AVX-512 generation), 15 GB RAM, g++ 13.3 `-O3 -march=native`. The VM is shared: repeated runs
of the same command vary (a(8) took between 64 and 68 CPU-seconds with the final code within
one hour); the figures below are the fastest runs.

| n | a(n) | matches OEIS | CPU time | wall time, 4 threads | wall time, 1 thread |
|---|------|--------------|----------|----------------------|---------------------|
| 1 | 1 | yes | < 0.01 s | 0.15 s (*) | 0.15 s (*) |
| 2 | 0 | yes | < 0.01 s | 0.15 s (*) | 0.15 s (*) |
| 3 | 1 | yes | < 0.01 s | 0.15 s (*) | 0.15 s (*) |
| 4 | 6 | yes | < 0.01 s | 0.15 s (*) | 0.15 s (*) |
| 5 | 72 | yes | < 0.01 s | 0.15 s (*) | 0.15 s (*) |
| 6 | 2320 | yes | < 0.01 s | 0.15 s (*) | 0.15 s (*) |
| 7 | 245765 | yes | 0.03 s | 0.16 s (*) | 0.18 s (*) |
| 8 | 151182379 | yes | 63.6 s | 16.3 s | 64.4 s |
| 9 | **not computed** | unknown (not in OEIS) | estimated about 28 CPU-years, see below | — | — |

(*) almost all of it is start-up: building the factor table for integers below 2^24.

Brute-force checker `brute.py` (single thread, pure Python): n = 1..5 in 0.03 s each,
n = 6 in 0.06 s, n = 7 in 109 s; it returns 1, 0, 1, 6, 72, 2320, 245765.

## Files

| file | purpose |
|------|---------|
| `a006585.cpp` | the fast enumerator (C++17, `unsigned __int128`, threads) |
| `brute.py` | independent brute force on Python `Fraction`s; shares no code and no tricks with the fast program |
| `verify_dump.py` | checks a list of solutions term by term (exact sum 1, increasing, no duplicates) |
| `levels.cpp` | counts the nodes of the search tree exactly and draws random sub-ranges of it |
| `estimate.py` | turns timed sub-ranges into a CPU-time estimate with a bootstrap error |
| `test.sh`, `Makefile` | build and the quick test suite (`make test`, about a minute) |

## Build, run, resume, verify

    make                 # a006585, a006585_check (self-checking build), levels
    make test            # n <= 7: all methods, all code paths, brute force, shards

    ./a006585 8                      # count, all cores
    ./a006585 8 -t 1                 # one thread
    ./a006585 6 --dump sol6.txt      # also write every solution (small n)
    python3 verify_dump.py 6 sol6.txt
    python3 brute.py 6               # independent count;  --print lists the solutions

Checkpointing: with `--ckpt FILE` every finished job is appended to FILE (one line: job key,
count, number of nodes, CPU seconds) and flushed. Kill the program at any time and run the
same command again: finished jobs are skipped, only the jobs that were in flight are redone. A
torn last line is ignored. The file starts with a header recording n, prefix, split and chunk;
a file from a different configuration is refused.

    ./a006585 8 --ckpt n8.ckpt       # interrupt it, then run the same line again

Several machines: `--shard I/M` runs every M-th job of the (deterministic) job list starting
with job I; each shard writes its own checkpoint. A final call that reads all of them finds
nothing left to do and prints the total:

    ./a006585 8 --shard 0/3 --ckpt s0.ckpt      # on machine 0  (prints a partial count)
    ./a006585 8 --shard 1/3 --ckpt s1.ckpt      # on machine 1
    ./a006585 8 --shard 2/3 --ckpt s2.ckpt      # on machine 2
    ./a006585 8 --ckpt total.ckpt --merge s0.ckpt --merge s1.ckpt --merge s2.ckpt

A total is printed as `count=` only when every job of the list is accounted for; otherwise the
line says `partial_count=` and `INCOMPLETE`.

Options for cross-checks (all must give the same count): `--old` (other two-term solver),
`--kmax 0` (no quadratic method), `--smallp 2`, `--sieve --force128` (large-number code paths
everywhere), `--split D` and `--chunk C` (other job partitions), `-t T`.

## Algorithm

### Search tree and bounds

Terms are chosen in increasing order. A node is (k, r, m): k terms are still to be chosen,
r = p/q > 0 is the remaining sum in lowest terms, m is the last chosen term (0 at the root,
where r = 1). For k >= 2 the next term x satisfies

* `x > m` (terms increase);
* `1/x < r`, i.e. `x >= floor(q/p) + 1` — the other k−1 terms are positive, so 1/x cannot use
  up the whole remainder;
* `r < k/x`, i.e. `x <= floor((k*q − 1)/p)` — the k remaining terms are distinct and all
  `>= x`, so their reciprocals sum to less than k/x.

These are necessary conditions, so nothing is lost; every x in the range is tried. For k = 1
the node is a solution iff p = 1 and q > m. For k = 2 nothing is looped over, see below. The
loop over the third-to-last term (k = 3) is where all the time goes: it has one iteration per
"two-terms-left node".

### Exact arithmetic

Everything that decides or counts is integer arithmetic; there is no floating point (doubles
only print timings). Numerators and denominators are `unsigned __int128`. Before a level is
entered the program checks that `q*x_max` and `p*x_max` stay below 2^125 and stops with an
error otherwise; multiplications that could exceed that are done with
`__builtin_mul_overflow`. Nothing can overflow silently. When `q*x_max` and `p*x_max` are
below 2^61 the same code runs on 64-bit integers (it is a template); `--force128` disables
that. For n = 9 the largest denominator is about 3.4·10^26 < 2^89.

### Reducing the remainder without a gcd

The program carries the prime factorisation of q. After choosing x the new remainder is
D/(q·x) with D = p·x − q. Since gcd(p,q) = 1, a prime π can divide both D and q·x only if it
divides both q and x. For such a prime let e_q, e_x be its exponents in q and x:

* e_x > e_q: π^(e_q) divides D exactly; the new denominator has exponent e_x;
* e_x < e_q: π^(e_x) divides D exactly; the new denominator has exponent e_q;
* e_x = e_q = e: D is divisible by π^e and possibly more; divide while possible (at most 2e
  times); the new exponent is 2e minus the number of divisions.

So the reduced remainder and the factorisation of its denominator come from the exponents
alone. x is factored by a table of smallest prime factors (x < 2^24) or by a segmented sieve
that stores the factorisation of every integer of a block of 65536 (larger x; exact divisions
by multiplication with inverses modulo 2^64). The self-checking build compares every
factorisation with trial division and every reduction with a plain gcd.

### The last two terms

A two-terms-left node is: P/Q in lowest terms, previous term x; count the pairs x < y < z
with 1/y + 1/z = P/Q.

**Lemma.** Clearing denominators, (P·y − Q)(P·z − Q) = Q². With d = P·y − Q the solutions
y < z correspond one to one to the divisors d of Q² with d < Q and d ≡ −Q (mod P):
y = (Q+d)/P, z = (Q+Q²/d)/P. (If d ≡ −Q then Q²/d ≡ −Q too, because Q is invertible modulo
P, so z is an integer.) Writing d = Q·a/b in lowest terms, the same solutions are the pairs
(a,b) of coprime divisors of Q with a < b, a·b | Q and P | a+b; then y = c·Q/b, z = c·Q/a
with c = (a+b)/P. The condition y > x reads d > P·x − Q.

Four exact methods are implemented for this count.

1. **b-loop** (`solve2`). For every divisor b of Q with b > P/2 the admissible a are
   a ≡ −b (mod P), a ≤ min(b−1, Q/b), a | Q/b, gcd(a,b) = 1. One candidate per b when
   P² > 2Q.
2. **d-loop** (`solve2`). Every divisor d < Q of Q² is tested for d ≡ −Q (mod P). Used when
   P is tiny (many solutions; the cost is proportional to the output).
3. **Meet in the middle** (`solve2m`), the workhorse. Split the primes of Q into two groups,
   Q = Q1·Q2. Every divisor of Q² is uniquely d = d1·(Q2²/d2) with d1 | Q1², d2 | Q2², and

       Q + d ≡ 0 (mod P)   <=>   Q2·d1 + Q1·d2 ≡ 0 (mod P)

   (multiply by d2 and divide by Q2, both invertible modulo P). The residues Q2·d1 mod P go
   into a Bloom filter; for every residue r of Q1·d2 the value P − r is looked up. A hit is
   resolved exactly through hash chains, and only then the pair (a,b) is built from the
   exponents and a < b, P | a+b (re-checked, the program aborts if it ever failed) and y > x
   are tested. Cost: τ(Q1²) + τ(Q2²) modular multiplications instead of τ(Q) or τ(Q²)/2
   candidates, independent of the size of P. The map d → Q²/d preserves the congruence and
   swaps a and b, so for one prime of the second group only the exponents 0..e are
   generated: a match with exponent < e stands for the pair {d, Q²/d} (the member with a < b
   is taken), a match with exponent = e is kept iff a < b. Residues are multiplied with
   Shoup's method (integer only, modulus below 2^62). Requires 2 ≤ P < 2^62 (residues must
   be nonzero); other P go to methods 1/2.
4. **Quadratic method** (`solve2q`) for the upper half of every range, where x > Q/P
   (E = P·x − Q > 0, the previous term is already "small"). With e = Q/(ab):

       y > x  =>  b < c·Q/x  =>  a = c·P − b > c·E/x;      b > a  =>  b > c·P/2;
       Q = e·a·b  =>  c²·e < K := 2·Q·x/(E·P).

   So only the few pairs (c, e) with e | Q and c²·e < K can occur, and for each one a and b
   are the two roots of t² − c·P·t + Q/e: the discriminant must be a perfect square (integer
   Newton square root after a quadratic-residue filter), then gcd(a,b) = 1 and y > x are
   tested. A solution determines (c, e) and vice versa, so nothing is counted twice. K is
   bounded from above with integer arithmetic; if the bound exceeds `--kmax` (default 64) the
   node goes to method 3. In the n = 9 samples below 48 % of all nodes are handled this way.

Size tests used by methods 1–3 before any work (all are necessary conditions):
y < z gives y < 2Q/P, so P·x ≥ 2Q means no solution; if E > 0 then a > E/x and b > a, so
(⌊E/x⌋+1)(⌊E/x⌋+2) ≤ Q is necessary, and so is E < (2Q/P)².

`--old` uses methods 1/2 only. The default uses 4 where it applies, otherwise 3, and 1/2 for
P < 64 or P ≥ 2^62. The self-checking build (`a006585_check`) solves every node that method 3
or 4 handled a second time with methods 1/2 and aborts on any difference.

### Jobs, load balancing, checkpoints

The tree is cut at prefix length `--split` (default n−4, four terms left). For every such
prefix the exact number of two-terms-left nodes below each value of the next term is computed
(cheap), and consecutive values are grouped into jobs of about `--chunk` nodes (default 2^24).
A single prefix with three terms left and more than `--chunk` values of the next term is cut
into ranges of that term. Jobs are sorted by weight, largest first, and worker threads take the
next job from a shared atomic counter (dynamic load balancing; with 2^24-node jobs four threads
give 3.9× on a(8)). Every job is independent and has a key (prefix plus range); the count is
the sum over jobs.

Because the weights are exact, each job checks that it visited exactly the predicted number of
nodes, and the grand total of nodes must equal the predicted total; the program aborts
otherwise. This guards against lost or doubled ranges.

For n = 9, `--chunk 4294967296` gives 314,375 jobs (27 s to generate, 0.43 GB of memory); the
jobs sum to 713,870,151,151,715 nodes, the same number `levels.cpp` finds with separate code.

## Verification

All of the following were run and agree.

* `brute.py` (plain nested loops on `Fraction`s, no divisor tricks) gives 1, 0, 1, 6, 72,
  2320 for n = 1..6 — and 245765 for n = 7 (109 s).
* For n = 1..6 the *sets of solutions* written by `a006585 --dump` and by `brute.py --print`
  are identical, and `verify_dump.py` confirms every listed solution for n ≤ 7 (exact sum,
  strictly increasing, no duplicates).
* The fast program gives a(1..8) = 1, 0, 1, 6, 72, 2320, 245765, 151182379.
* a(8) = 151182379 was reproduced in each of these configurations: default (4 threads and 1
  thread); `--old` (210 CPU-s); `--kmax 0` (71 CPU-s); `--smallp 2 --kmax 0`;
  `--sieve --force128` (201 CPU-s); `--split 3` (139 jobs); `--chunk 100000`, `--chunk 300000
  --kmax 1023`; killed after a few seconds and resumed from the checkpoint (also with a torn
  line appended to the file); three shards merged.
* Self-checking build: all of n = 7 in every mode, two shards of twelve of n = 8, and 180
  random sub-ranges of the n = 9 tree (407,601 nodes, terms up to 3·10^13, 128-bit
  denominators): every factorisation, every reduction and every two-term count agreed with the
  second computation.
* The 2,160 random n = 9 sub-ranges used for the estimate (138 million nodes) were counted by
  the meet-in-the-middle-only version of the program and by the final version (quadratic
  method in the upper half): identical solution counts in every range. The 180 ranges above
  were also run with `--old` and with `--kmax 0 --sieve --force128`: identical.
* A deliberate misuse found during testing: sending numerator-1 nodes to method 3 (old option
  value `--smallp 1`) gives a wrong count, because that method needs P ≥ 2. The default never
  did that; the program now refuses it (the option is clamped to 2 and the solver aborts on
  P < 2).

## Size of the search

`levels N` counts the tree exactly (same bounds, separate code, plain gcd).

| n | prefixes with three terms left | two-terms-left nodes W(n) |
|---|-------------------------------|---------------------------|
| 7 | 1,107 | 57,534 |
| 8 | 99,160 | 150,395,004 |
| 9 | 242,481,585 | 713,870,151,151,715 |

W grows by a factor 2,600 from 7 to 8 and 4.7 million from 8 to 9. For n = 9 the nodes are
spread almost evenly over the logarithm of the range length R of the third-to-last term: every
octave from 2^20 to 2^44 holds between 1.5 % and 7.5 % of them (about 4 % each from 2^26 to
2^40). The largest single range belongs to the prefix
2, 3, 7, 43, 1807, 3263443 (remainder 1/10650056950806): 2.1·10^13 values.

The cost per node also grows: a(8) spends 0.42 µs per node, n = 9 nodes cost about 1.25 µs on
average (0.1 µs in the smallest ranges, up to 2.8 µs in some of the largest), because the
denominators have more prime factors.

## Feasibility of a(9)

Method: `levels 9 --sample K LEN SEED` draws, inside every bucket 2^i ≤ R < 2^(i+1), K nodes
uniformly at random and prints a window of up to LEN consecutive values of the third-to-last
term around each (the whole range if it is shorter; windows are placed so that every node of a
prefix is equally likely to be covered). `a006585 9 --samples FILE` runs each window to
completion on all four cores and reports nodes, solutions and CPU time. `estimate.py`
multiplies the measured cost per node of each bucket with the exact number of nodes in the
bucket; the error is a bootstrap over the windows.

    ./levels 9 --sample 48 100000 1 > levels9.txt
    ./a006585 9 --samples levels9.txt > timed9.txt
    python3 estimate.py levels9.txt timed9.txt

The method was validated on n = 8: the estimate from 1,104 windows was 79 CPU-s, the full run
took 78 CPU-s at that time.

Result for n = 9. Two independent sample sets (seeds 1 and 2), 48 windows per bucket each,
2,160 windows and 138 million nodes per set. Each set was timed several times, because the
machine itself is noisy:

| sample set | estimates from repeated timings (CPU-years) | 95 % bootstrap interval of one timing |
|------------|---------------------------------------------|----------------------------------------|
| seed 1 | 26.9, 30.1, 28.4, 28.7 | ± 5 % (e.g. 25.6 – 28.2 for the first) |
| seed 2 | 26.4, 27.6, 29.3 | ± 5 % (e.g. 25.0 – 27.6 for the first) |

**Estimate: about 28 CPU-years** (mean of the seven timings 28.2, i.e. 8.9·10^8 CPU-seconds or
about 247,000 core-hours) on cores like the ones described above; a(8) = 64–68 CPU-s on the
same cores is the calibration point. The two sample sets agree within the sampling error
(about ±5 %); the timings of one and the same set scatter by about ±7 %, which is the machine.
Not covered by either: different hardware, and whether a rented "vCPU" is a core or a
hyperthread. A sensible planning range is **22 – 36 core-years** of 2 GHz-class server cores.

What that means in hardware:

| hardware | wall time for one run |
|----------|----------------------|
| this VM (4 cores) | about 7 years |
| one 64-core server | about 5 months |
| 256 cores | about 6 weeks |
| 1,000 cores | about 10 days |

Memory is not a constraint: 0.43 GB per process was measured for the n = 9 job list and the
factor tables, and each thread adds about 10 MB (sieve block and work arrays).
Disk: one checkpoint line per job, about 20 MB in total. Any 64-bit CPU with a compiler that
has `__int128` works; no GPU is used. The work splits into 314,375 independent jobs of about
1.5 core-hours on average (a few hours at most), so it suits a cluster or spot instances:
`--shard I/M` with one checkpoint file per machine.

The cross-check more than doubles this (see below): plan for roughly 60–65 core-years in
total.

How the methods compare on these samples: with divisor loops only (`--old`) the heaviest
subtree costs 12–780 µs per node instead of about 1; with meet in the middle but without the
quadratic method (`--kmax 0`) the same estimate is 35.8 CPU-years (one timing, taken next to
the 30.1 above).

## How a(9) would be cross-checked before it is called final

Not done, because a(9) has not been run. The plan:

1. Run A: default methods, `--chunk 4294967296`, checkpoints per shard, merged at the end.
   Every job must pass the node-count check.
2. Run B, independent of A in everything that can be varied: another job partition
   (`--chunk 3000000000`, so no job boundary coincides), `--kmax 0` (the upper half of every
   range is then solved by meet in the middle instead of the quadratic method), another
   compiler and other machines. B costs about 1.2 times A (about 35 CPU-years). A and B must
   give the same total.
3. If they differ: repeat B's settings with A's partition and compare the checkpoints job by
   job to locate the difference, then examine that job with `a006585_check` and `--old`.
4. Spot checks with the slow, independent methods on random jobs: `a006585_check` (methods 1/2
   against 3/4 at every node, trial division, plain gcd) and `--old --sieve --force128`.

What A and B still share is the term ranges, the sieve, the reduction step and method 3 for
the lower half of every range. Those are the parts covered by the n ≤ 8 results, by `brute.py`
and by the self-checking build; a completely separate second implementation of the n = 9
search (other language, GMP) would be the stronger check and costs at least as much again.

## What was tried and did not work, and what is left

* A method for the last *three* terms that avoids the loop over the third-to-last term would
  change the picture completely. The identities are there — with D_i = p·x_i − q,
  D_x·D_y·D_z = q²(D_x + D_y + D_z + 2q), and u = p·x·y − q(x+y) must divide q·x·y — but
  every parametrisation tried either loops over as many values as the plain loop or needs the
  factorisation of very many 90–130 bit numbers. No sublinear exact method was found.
* The lower half of every range (x < Q/P) has no size restriction that could be used like in
  method 4; it is solved by meet in the middle and is where most of the remaining time goes
  (on the heaviest subtree a meet-in-the-middle node costs about 3,700 cycles, a quadratic one
  about 850 including the sieve).
* Not done: vectorising the residue generation and the filter look-ups of method 3 (AVX-512
  IFMA would fit, residues are below 2^50 for n = 9). A guess, not a measurement: 1.3–1.5×.
