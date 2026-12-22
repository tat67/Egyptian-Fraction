#!/usr/bin/env python3
"""Shapes of the known 43-element solutions, and cross-checks against the proved / exhausted statements (exact arithmetic).

    python3 tests/classify_solutions.py solutions_min.txt runs/solutions_plain_search.txt        (from antichain/)
Checks (exit code 1 if one fails):
  A. every set has 2..5 elements > 1140                     (proved: NOTES 7; a set outside this range would refute the proof)
  B. no element is a prime power                            (lemma L1)
  C. every set of the list that lies in F(101,3000,4), F(61,285,4) or F(101,228,5) is in the plain_search list
                                                            (NOTES 9.4: these families were searched exhaustively)
"""
import sys
from collections import Counter
from fractions import Fraction as Fr
from math import gcd
L = [tuple(map(int, l.split())) for l in open(sys.argv[1])]
mine = {tuple(map(int, l.split())) for l in open(sys.argv[2])}
PR = [p for p in range(2, 1200) if all(p % q for q in range(2, int(p**.5) + 1))]
def iroot(n, k):
    lo, hi = 1, 1 << (n.bit_length() // k + 1)
    while lo < hi:
        m = (lo + hi + 1) // 2
        if m**k <= n: lo = m
        else: hi = m - 1
    return lo
def small_factor(n): return next((p for p in PR if n % p == 0), None)
def is_prime(n):                                              # used only to *refute* "prime power": Miller-Rabin compositeness is a proof
    if n < 2: return False
    if n in PR: return True
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in PR[:20]:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def maybe_prime_power(n):
    p = small_factor(n)
    if p:
        while n % p == 0: n //= p
        return n == 1
    return any(iroot(n, k)**k == n and is_prime(iroot(n, k)) for k in range(1, n.bit_length() // 10 + 2))
def fac(n):
    f = []
    for p in PR:
        while n % p == 0: f.append(p); n //= p
    return f if n == 1 else None
semi = {n for n in range(6, 1141) for f in [fac(n)] if f and len(f) == 2 and f[0] != f[1]}
J, parts, el, cat = Counter(), Counter(), set(), Counter()
inF, bad = [], []
nonsemi = 0
for t in L:
    small = tuple(x for x in t if x <= 1140); large = t[len(small):]
    J[len(large)] += 1; parts[small] += 1; el.update(t)
    if any(x not in semi for x in small): nonsemi += 1
    rho = 1 - sum(Fr(1, x) for x in small); D = rho.denominator
    if all(D % x == 0 for x in large): cat["every large element divides the denominator D of 1 - sum(small part)"] += 1
    else: cat["some prime power of the large elements cancels in their sum (large element not dividing D)"] += 1
    # membership in F(B,W,J): core = semiprimes pq with q <= B (here all <= 1140 or not), fixers squarefree, >= 3 primes, | D, <= 10^30
    core = [x for x in t if x in semi or (x > 1140 and (lambda f: f and len(f) == 2 and f[0] != f[1])(fac(x)))]
    fix = [x for x in t if x not in core]; r = 1 - sum(Fr(1, x) for x in core); D = r.denominator
    B = max(fac(x)[-1] for x in core)
    if all(D % x == 0 and x <= 10**30 for x in fix):
        ff = [fac(x) for x in fix]
        if all(f and len(f) >= 3 and len(set(f)) == len(f) for f in ff):
            k = len(fix)
            if (k == 4 and B <= 101 and r <= Fr(1, 3000)) or (k == 4 and B <= 61 and r <= Fr(1, 285)) or (k == 5 and B <= 101 and r <= Fr(1, 228)):
                inF.append(t)
okA = set(J) <= {2, 3, 4, 5}; pp = [x for x in el if maybe_prime_power(x)]; okC = all(t in mine for t in inF)
print("sets: %d (distinct: %d); of these in %s: %d" % (len(L), len(set(L)), sys.argv[2], sum(t in mine for t in L)))
print("number of elements > 1140:", ", ".join("%d: %d sets" % x for x in sorted(J.items())))
print("largest element: %d digits; sets with an element >= 2^64: %d, >= 2^128: %d" % (len(str(max(el))), sum(max(t) >= 2**64 for t in L), sum(max(t) >= 2**128 for t in L)))
print("sets with an element <= 1140 that is not a product of two distinct primes: %d" % nonsemi)
for k, v in cat.most_common(): print("%6d  %s" % (v, k))
print("distinct small parts (elements <= 1140): %d; sets per part, largest first: %s ..." % (len(parts), [v for _, v in parts.most_common(8)]))
p, v = parts.most_common(1)[0]; r = 1 - sum(Fr(1, x) for x in p)
print("the most frequent small part (%d sets, %d elements), 1 - sum = %s:\n  %s" % (v, len(p), r, " ".join(map(str, p))))
print("A. 2..5 elements > 1140 in every set:", okA)
print("B. no prime powers among the %d distinct elements: %s" % (len(el), not pp))
print("C. sets inside the exhausted families: %d, all in the plain_search list: %s" % (len(inF), okC))
sys.exit(0 if okA and not pp and okC else 1)
