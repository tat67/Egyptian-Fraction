#!/usr/bin/env python3
"""Independent check of a solution list written by  ./a006585 N --dump FILE.

usage: verify_dump.py N FILE

Every line must hold N strictly increasing positive integers whose reciprocals sum to exactly 1
(checked with Python's exact rational arithmetic), and no line may occur twice.  Prints the
number of solutions.
"""
import sys
from fractions import Fraction


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    n = int(sys.argv[1])
    seen = set()
    for lineno, line in enumerate(open(sys.argv[2]), 1):
        xs = tuple(int(t) for t in line.split())
        if len(xs) != n:
            sys.exit(f"line {lineno}: {len(xs)} terms instead of {n}")
        if xs[0] < 1 or any(a >= b for a, b in zip(xs, xs[1:])):
            sys.exit(f"line {lineno}: terms are not strictly increasing positive integers")
        if sum(Fraction(1, x) for x in xs) != 1:
            sys.exit(f"line {lineno}: the reciprocals do not sum to 1")
        if xs in seen:
            sys.exit(f"line {lineno}: duplicate solution")
        seen.add(xs)
    print(f"n={n} verified solutions={len(seen)}")


if __name__ == "__main__":
    main()
