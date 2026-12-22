#!/usr/bin/env python3
"""Exact check of antichain Egyptian-fraction representations of 1.

Each non-empty line of the input file is a set T of positive integers.
For every line the script checks, with exact rational arithmetic only:
  (1) the elements are distinct integers >= 2,
  (2) sum_{n in T} 1/n == 1,
  (3) no element divides another one,
  (4) with SIZE given: the set has exactly SIZE elements;
and that no set is listed twice.  With -q only failing lines and the summary are printed.
Usage: python3 verify_antichain.py solutions_min.txt [SIZE] [-q]
"""
import sys
from fractions import Fraction

def check(T):
    if len(set(T)) != len(T) or min(T) < 2:
        return False, "not distinct integers >= 2"
    s = sum(Fraction(1, n) for n in T)
    if s != 1:
        return False, "sum = %s" % s
    S = sorted(T)
    for i, a in enumerate(S):
        for b in S[i + 1:]:
            if b % a == 0:
                return False, "%d divides %d" % (a, b)
    return True, "ok"

def main():
    args = [a for a in sys.argv[1:] if a != "-q"]
    quiet = "-q" in sys.argv[1:]
    size = int(args[1]) if len(args) > 1 else None
    seen, good, bad = set(), 0, 0
    with open(args[0]) as f:
        for ln, line in enumerate(f, 1):
            T = [int(x) for x in line.split()]
            if not T:
                continue
            ok, msg = check(T)
            if ok and size is not None and len(T) != size:
                ok, msg = False, "wrong number of elements"
            if ok and frozenset(T) in seen:
                ok, msg = False, "the same set occurs on an earlier line"
            seen.add(frozenset(T))
            bad += not ok
            good += ok
            if not ok or not quiet:
                print("line %d: |T| = %d, max = %d, sum == 1 and antichain: %s (%s)"
                      % (ln, len(T), max(T), ok, msg))
    print("%d distinct valid sets, %d invalid lines" % (good, bad))
    ok_all = bad == 0 and good > 0
    print("ALL OK" if ok_all else "FAILURE")
    return 0 if ok_all else 1

if __name__ == "__main__":
    sys.exit(main())
