#!/usr/bin/env python3
"""Brute-force reference counter for OEIS A006585.

Counts (and optionally prints) the solutions of

    1 = 1/x_1 + 1/x_2 + ... + 1/x_n,     0 < x_1 < x_2 < ... < x_n,

by plain nested loops over exact fractions.  It shares no code with the fast
program a006585.cpp and uses none of its tricks: no divisor enumeration, no
factorisation, no closed form for the last two terms.  The only facts used are

  * the terms increase, so the next term x is at least (previous term) + 1;
  * the remaining sum r is positive and every later term is larger than x, so
    1/x <= r, with 1/x == r only if x is the last term;
  * the k remaining terms are all >= x, so r <= k/x, i.e. x <= k/r.

The last term is not searched: it is read off as 1/r and accepted when it is an
integer larger than the previous term.

Usage:  brute.py N [--print]
"""
import sys
from fractions import Fraction


def search(k, r, prev, prefix, out):
    """k terms still to choose, r = remaining sum (> 0), prev = last chosen term."""
    if k == 1:
        if r.numerator == 1 and r.denominator > prev:
            if out is not None:
                out.append(prefix + [r.denominator])
            return 1
        return 0
    total = 0
    lo = max(prev + 1, r.denominator // r.numerator + 1)      # 1/x < r strictly (k >= 2)
    hi = (k * r.denominator) // r.numerator                    # x <= k/r
    for x in range(lo, hi + 1):
        rest = r - Fraction(1, x)
        if rest > 0:
            total += search(k - 1, rest, x, prefix + [x], out)
    return total


def main():
    n = int(sys.argv[1])
    out = [] if "--print" in sys.argv else None
    sys.setrecursionlimit(10000)
    total = search(n, Fraction(1), 0, [], out)
    if out is not None:
        for s in out:
            print(" ".join(map(str, s)))
    print(f"brute.py n={n} count={total}", file=sys.stderr if out is not None else sys.stdout)


if __name__ == "__main__":
    main()
