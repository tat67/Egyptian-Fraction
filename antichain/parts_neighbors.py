#!/usr/bin/env python3
"""parts_neighbors.py -- new small parts S' near known ones (search only).

From each known part S (elements <= 1140 of a known solution) form
  swap: S - {s} + {t},   drop: S - {s},   add: S + {t}
with t from the pool of admissible elements <= 1140 (squarefree semiprimes, and products of three distinct primes that
neither divide nor are divided by an element of S').  Keep S' if it is an antichain, 38 <= |S'| <= 41, 0 < rho' = 1 - sum
1/S' <= RHOMAX and the numerator of rho' (lowest terms) is at most AMAX.  Exact integer arithmetic throughout.
Output: one part per line (ascending), sorted by numerator of rho', parts already given excluded.

usage: python3 parts_neighbors.py KNOWN_PARTS AMAX [--rhomax P/Q] [--rounds R]   (round r uses the parts of round r-1 as seeds)
"""
import sys, argparse
from math import gcd

def factor_small(n):
    f = []; d = 2
    while d * d <= n:
        while n % d == 0: f.append(d); n //= d
        d += 1
    if n > 1: f.append(n)
    return f

def pool_elements():
    out = []
    for n in range(6, 1141):
        f = factor_small(n)
        if len(set(f)) == len(f) and len(f) in (2, 3): out.append(n)
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('parts'); ap.add_argument('amax', type=int)
    ap.add_argument('--rounds', type=int, default=1)
    ap.add_argument('--rhomax', default='1/1000', help='upper bound for rho (a fraction)')
    A = ap.parse_args()
    rnum, rden = map(int, A.rhomax.split('/'))
    known = [tuple(sorted(map(int, l.split()))) for l in open(A.parts) if l.strip()]
    pool = pool_elements()
    L = 1
    for x in range(2, 1141): L = L * x // gcd(L, x)      # common denominator of all 1/x, x <= 1140
    c = {x: L // x for x in range(2, 1141)}
    seen = set(known); found = {}
    seeds = known
    for r in range(A.rounds):
        new = []
        for S in seeds:
            Ss = set(S); tot = sum(c[x] for x in S)
            def consider(T, tsum, size):
                if not 38 <= size <= 41: return
                num = L - tsum
                if num <= 0 or num * rden > rnum * L: return       # 0 < rho' <= RHOMAX (exact)
                g = gcd(num, L)
                if num // g > A.amax: return
                key = tuple(sorted(T()))
                if key in seen: return
                # antichain check (only the changed element can break it; S itself is an antichain)
                seen.add(key); found[key] = num // g; new.append(key)
            # drop
            for s in S:
                consider(lambda: Ss - {s}, tot - c[s], len(S) - 1)
            for t in pool:
                if t in Ss: continue
                if any(t % x == 0 or x % t == 0 for x in S):
                    # t comparable with some element: only a swap removing that (single) element can work
                    comp = [x for x in S if t % x == 0 or x % t == 0]
                    if len(comp) == 1:
                        s = comp[0]; consider(lambda: (Ss - {s}) | {t}, tot - c[s] + c[t], len(S))
                    continue
                consider(lambda: Ss | {t}, tot + c[t], len(S) + 1)
                for s in S:
                    consider(lambda: (Ss - {s}) | {t}, tot - c[s] + c[t], len(S))
        sys.stderr.write('round %d: %d seeds -> %d new parts\n' % (r + 1, len(seeds), len(new)))
        seeds = new
    for key in sorted(found, key=lambda k: found[k]):
        print(' '.join(map(str, key)))

if __name__ == '__main__':
    main()
