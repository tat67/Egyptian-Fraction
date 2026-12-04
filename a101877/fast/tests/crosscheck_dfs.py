#!/usr/bin/env python3
"""Gate 3a: compare ef (mode witness) with the complete enumeration of a101877_dfs.cpp (mode count, an
independent depth-first enumerator that counts ALL sets with maximum K) for n <= 5 (optionally 6):
for every K in the range, ef must answer FOUND exactly when the count is positive.
usage: crosscheck_dfs.py <ef binary> <dfs binary> [nmax=5]"""
import sys, subprocess, re
from fractions import Fraction
ef, dfs = sys.argv[1], sys.argv[2]; nmax = int(sys.argv[3]) if len(sys.argv) > 3 else 5
A = {2: 6, 3: 24, 4: 65, 5: 184, 6: 469}
tot = skipped = 0
for n in range(2, nmax + 1):
    lo = 2 if n <= 4 else A[n] - 40; hi = A[n] + (25 if n <= 5 else 6); feas = []
    for K in range(lo, hi + 1):
        d = subprocess.run([dfs, "count", str(n), str(K)], capture_output=True, text=True).stdout
        m = re.search(r"count=(\d+)", d); cnt = int(m.group(1)) if m else 0
        if not m: assert ("NONE" in d) or ("not a candidate" in d) or ("below" in d) or ("cannot" in d), d
        e = subprocess.run([ef, "witness", str(n), str(K), "quiet=1", "threads=1"], capture_output=True, text=True).stdout
        if "UNSUPPORTED" in e: skipped += 1; continue      # Delta >= 1: outside the solver's domain (K far above a(n))
        got = "FOUND" in e; assert got or "NONE" in e, e
        if got:
            S = [int(v) for v in e.split("S=")[1].split(",")]
            assert K in S and max(S) == K and len(set(S)) == len(S) and sum(Fraction(1, x) for x in S) == n
            feas.append(K)
        if got != (cnt > 0): print(f"MISMATCH n={n} K={K}: ef={got} dfs count={cnt}"); sys.exit(1)
        tot += 1
    print(f"n={n}: K in [{lo},{hi}] agree; K with a set of maximum K: {feas}", flush=True)
print(f"cross-check against complete enumeration: {tot} (n,K) pairs agree, 0 mismatches ({skipped} pairs skipped: Delta >= 1)")
