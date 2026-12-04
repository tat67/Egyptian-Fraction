#!/usr/bin/env python3
"""Gate 3b: differential test of the pruning rules across the feasibility threshold.
For a random target r = n + s/q (small denominator) the script scans K upwards from the first K with
H_K >= r until the first K with a representation, plus a few more K, in mode prove and mode witness.
Every instance is solved three times:
  (A) default (option lists, joins, dominance clauses, equal-sum classes),
  (B) without the dominance rules (nodom=1 nocanon=1),
  (C) plain Lagrangian branch and bound, no lists (nolist=1 nodom=1 nocanon=1 nojoin=1).
The FOUND/NONE answers must agree, every witness is checked with Fractions, and for integer r the
first feasible K must be the known a(n).   usage: differential.py <ef binary> <targets> <seed> [nmax]"""
import sys, random, subprocess
from fractions import Fraction
ef = sys.argv[1]; ntargets = int(sys.argv[2]); seed = int(sys.argv[3]); nmax = int(sys.argv[4]) if len(sys.argv) > 4 else 5
random.seed(seed)
KNOWN = {1: 1, 2: 6, 3: 24, 4: 65, 5: 184, 6: 469, 7: 1243}
cfgs = [[], ["nodom=1", "nocanon=1"], ["nolist=1", "nodom=1", "nocanon=1", "nojoin=1"]]
def run(mode, r, K, c):
    out = subprocess.run([ef, mode, f"{r.numerator}/{r.denominator}", str(K), "quiet=1", "threads=1", "tlimit=900"] + c, capture_output=True, text=True).stdout
    if "UNSUPPORTED" in out: return "U"
    if "FOUND" in out:
        S = [int(v) for v in out.split("S=")[1].split(",")]
        assert len(set(S)) == len(S) and max(S) <= K and min(S) >= 1 and (mode == "prove" or K in S) and sum(Fraction(1, x) for x in S) == r, "bad witness"
        return "Y"
    if "NONE" in out: return "N"
    return "?"
tot = yes = no = unsup = 0
for t in range(ntargets):
    if t == 0 and seed % 2 == 1: r = Fraction(random.randint(2, nmax))
    else: q = random.choice([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30]); r = Fraction(random.randint(2 * q, (nmax + 1) * q - 1), q)
    K = 1; H = Fraction(1)
    while H < r: K += 1; H += Fraction(1, K)
    first = None; extra = 0
    while extra < 6:
        for mode in ("prove", "witness"):
            res = [run(mode, r, K, c) for c in cfgs]
            if res[0] == "U": unsup += 1; continue
            if len(set(res)) != 1 or res[0] == "?":
                print(f"MISMATCH r={r} K={K} mode={mode}: {res}"); sys.exit(1)
            tot += 1; yes += res[0] == "Y"; no += res[0] == "N"
            if mode == "prove" and res[0] == "Y" and first is None: first = K
        if first is not None: extra += 1
        K += 1
        if K > 4000: break
    if r.denominator == 1 and int(r) in KNOWN: assert first == KNOWN[int(r)], f"a({r}) = {first}?"
    print(f"r={r}: first K with a representation = {first}", flush=True)
print(f"differential test seed={seed}: {tot} instances agree in all three configurations ({yes} feasible, {no} infeasible), {unsup} unsupported (Delta>=1), 0 mismatches")
