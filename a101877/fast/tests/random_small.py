#!/usr/bin/env python3
"""Gate 3: compare ef (the new solver) against the independent brute force on random small targets.
For each trial: K in [10, 34], a random subset S0 of [1..K], target r = sum_{S0} 1/s (feasible) or
r +/- 1/j for a random j (usually infeasible).  Both modes (prove, witness).  Instances with
Delta >= 1 are reported UNSUPPORTED by ef and skipped."""
import sys, random, subprocess, math
from fractions import Fraction
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from brute import decide
ef = sys.argv[1]; trials = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
random.seed(seed)
agree = skipped = yes = no = 0
for t in range(trials):
    K = random.randint(10, 34)
    S0 = [x for x in range(1, K + 1) if random.random() < random.choice([0.6, 0.8, 0.9, 0.97])]
    r = sum((Fraction(1, x) for x in S0), Fraction(0))
    kind = random.random()
    if kind < 0.45:
        j = random.randint(2, K); r2 = r + random.choice([-1, 1]) * Fraction(1, j)
        if r2 > 0: r = r2
    elif kind < 0.6:
        r = r + Fraction(random.randint(1, 5), random.choice([2, 3, 4, 6, 8, 12, 24, 30, 36, 60]))
    mode = random.choice(["prove", "witness"])
    out = subprocess.run([ef, mode, f"{r.numerator}/{r.denominator}", str(K), "quiet=1", "threads=1"], capture_output=True, text=True).stdout
    if "UNSUPPORTED" in out: skipped += 1; continue
    got = "FOUND" in out
    if not got and "NONE" not in out:
        print("UNEXPECTED OUTPUT", out); sys.exit(1)
    want = decide(r.numerator, r.denominator, K, mode == "witness")
    if got != want:
        print(f"MISMATCH K={K} r={r} mode={mode}: ef={got} brute={want}\n{out}"); sys.exit(1)
    if got:
        S = [int(v) for v in out.split("S=")[1].split(",")]
        assert len(set(S)) == len(S) and max(S) <= K and (mode == "prove" or K in S) and sum(Fraction(1, x) for x in S) == r, "bad witness"
        yes += 1
    else: no += 1
    agree += 1
print(f"random small targets: {agree} agree ({yes} feasible, {no} infeasible), {skipped} skipped (Delta>=1), 0 mismatches")
