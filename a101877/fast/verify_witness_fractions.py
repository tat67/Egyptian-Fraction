#!/usr/bin/env python3
"""Independent exact verifier for A101877 witnesses (shares no code with the solvers).

usage: verify_witness_fractions.py n expected_max witness_file

The file holds one positive integer per line (ascending) or a comma separated list.
Checks: entries are distinct positive integers, max == expected_max, and
sum_{s in S} 1/s == n exactly, computed (a) with fractions.Fraction (balanced tree summation) and
(b) with the integer identity sum_{s} L/s == n*L, L = lcm(S).  Prints PASS/FAIL, exit code 0/1.
"""
import sys, math
from fractions import Fraction

def tree_sum(fr):
    fr = list(fr)
    while len(fr) > 1:
        nxt = [fr[i] + fr[i + 1] for i in range(0, len(fr) - 1, 2)]
        if len(fr) % 2: nxt.append(fr[-1])
        fr = nxt
    return fr[0] if fr else Fraction(0)

def main():
    n = Fraction(sys.argv[1]); mx = int(sys.argv[2]); txt = open(sys.argv[3]).read()
    S = [int(t) for t in txt.replace(',', ' ').split()]
    ok = True
    if len(S) != len(set(S)): print("FAIL: repeated entries"); ok = False
    if not S or min(S) < 1: print("FAIL: non-positive entry"); ok = False
    if S != sorted(S): print("note: entries are not ascending")
    if ok and max(S) != mx: print(f"FAIL: max is {max(S)}, expected {mx}"); ok = False
    if ok:
        tot = tree_sum(Fraction(1, s) for s in S)
        if tot != n: print(f"FAIL: Fraction sum is {float(tot)!r} != {n}"); ok = False
        L = 1
        for s in S: L = L * s // math.gcd(L, s)
        if sum(L // s for s in S) * n.denominator != n.numerator * L: print("FAIL: lcm identity"); ok = False
        if ok: print(f"PASS: |S|={len(S)} max={max(S)} sum 1/s == {n} exactly (Fraction and lcm identity; lcm has {len(str(L))} digits)")
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
