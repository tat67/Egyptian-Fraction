#!/usr/bin/env python3
"""Gate 3d: test of the sub-problem mechanism (dumpfix= / fixfile=) used by the re-rooting driver.
Instances are generated as in differential.py (random targets r = n + s/q, K within 4 of the
feasibility threshold on both sides, modes prove and witness).  Every instance is solved
  (R) directly with the default configuration (reference answer), and
  (S) by splitting: a deliberately weak run is stopped after a few nodes (nodelimit=), its open nodes are
      written as fix files (dumpfix=), and every open node is solved as an independent sub-problem
      (fixfile=) with a randomly chosen configuration -- recursively split again with probability 1/2.
      With dumprel= only the shallow open nodes are split off and the parent run is continued on the rest.
      The split answer is FOUND iff some sub-problem is FOUND, NONE iff all are NONE.
The answers must agree and every witness is checked with Fractions.  A wrong sign, a lost open node or an
invalid fixing in the dump would turn feasible instances into NONE and is detected here.
usage: split_test.py <ef binary> <targets> <seed> [nmax]"""
import sys, random, subprocess, tempfile, shutil, os, glob
from fractions import Fraction
ef = sys.argv[1]; ntargets = int(sys.argv[2]); seed = int(sys.argv[3]); nmax = int(sys.argv[4]) if len(sys.argv) > 4 else 6
random.seed(seed)
FULL = [[], ["nodom=1", "nocanon=1"], ["nolist=1", "nodom=1", "nocanon=1", "nojoin=1"]]
def weak():
    c = random.choice([["nolist=1", "nodom=1", "nocanon=1", "nojoin=1"], ["nodom=1", "nocanon=1"], []])
    return c + [f"rootiters={random.choice([1, 2, 5, 10, 30])}", f"rootrounds={random.choice([0, 0, 1])}", f"nodeiters={random.choice([2, 3, 8])}", "reiters=1", f"rounds={random.choice([0, 1])}"]
stats = {"split": 0, "subs": 0, "maxdepth": 0, "cont": 0}
def call(mode, r, K, extra):
    out = subprocess.run([ef, mode, f"{r.numerator}/{r.denominator}", str(K), "quiet=1", f"threads={random.choice([1, 1, 2])}", "tlimit=900"] + extra, capture_output=True, text=True).stdout
    if "UNSUPPORTED" in out: return "U"
    if " FOUND " in out:
        S = [int(v) for v in out.split("S=")[1].split(",")]
        assert len(set(S)) == len(S) and max(S) <= K and min(S) >= 1 and (mode == "prove" or K in S) and sum(Fraction(1, x) for x in S) == r, "bad witness"
        return "Y"
    if " UNDECIDED " in out: return "?"
    if " NONE " in out: return "N"
    raise RuntimeError("unexpected output: " + out[:300])
def solve_split(mode, r, K, fixfile, depth, tmp):
    """returns Y / N for the (sub-)problem, splitting it with weak node-limited runs"""
    stats["maxdepth"] = max(stats["maxdepth"], depth)
    pre = os.path.join(tmp, f"p{random.getrandbits(48):012x}")
    extra = ([f"fixfile={fixfile}"] if fixfile else [])
    cfg = weak()
    res = call(mode, r, K, cfg + extra + [f"nodelimit={random.choice([1, 2, 4, 8, 16, 64])}", f"out={pre}"])
    ans = "N"; rnd = 0
    while True:
        if res == "Y": return "Y"
        if res == "N": return ans
        # UNDECIDED: split off open nodes (all of them, or only the shallow ones: dumprel=)
        rnd += 1; d = f"{pre}_fix{rnd}"; os.mkdir(d)
        rel = random.choice([None, 0, 1, 3])
        out = subprocess.run([ef, mode, f"{r.numerator}/{r.denominator}", str(K), "quiet=1", "threads=1", f"out={pre}", f"dumpfix={d}"] + ([f"dumprel={rel}"] if rel is not None else []) + extra, capture_output=True, text=True).stdout
        kids = sorted(glob.glob(os.path.join(d, "node_*.fix")))
        lines = [l for l in out.splitlines() if l.startswith("node ")]
        last = [l for l in out.splitlines() if l.startswith("dumped=")]
        assert len(kids) == len(lines) and len(last) == 1, "dump failed: " + out[:300]
        remaining = int(last[0].split("remaining=")[1].split()[0])
        if not kids and remaining == 0: return ans      # every open node was closed by propagation when the checkpoint was loaded
        assert kids, "dump failed: " + out[:300]
        assert int(last[0].split("dumped=")[1].split()[0]) == len(kids)
        assert sum(float(l.split("weight=")[1].split()[0]) for l in lines) <= 1.0 + 1e-9
        stats["split"] += 1
        for kf in kids:
            stats["subs"] += 1
            if depth < 2 and random.random() < 0.5: a = solve_split(mode, r, K, kf, depth + 1, tmp)
            else: a = call(mode, r, K, random.choice(FULL) + [f"fixfile={kf}"])
            assert a in "YN", a
            if a == "Y": ans = "Y"      # keep going: every sub-problem is exercised
        if rel is None: return ans                      # all open nodes were handed to sub-problems
        if remaining == 0:
            assert not os.path.exists(pre + ".ckpt"); return ans
        stats["cont"] += 1                              # continue the parent on the nodes it kept
        res = call(mode, r, K, cfg + extra + ([f"nodelimit={random.choice([1, 4, 16])}"] if random.random() < 0.5 else []) + [f"out={pre}"])
tot = yes = no = unsup = 0
for t in range(ntargets):
    q = random.choice([1, 1, 1, 2, 3, 4, 5, 6, 8, 12]); r = Fraction(random.randint(3 * q, (nmax + 1) * q - 1), q)
    if t == 0: r = Fraction(nmax)
    K = 1; H = Fraction(1)
    while H < r: K += 1; H += Fraction(1, K)
    first = None
    while first is None and K <= 4000:          # locate the threshold with the default configuration
        a0 = call("prove", r, K, [])
        if a0 == "Y": first = K
        else: K += 1
    if first is None: continue
    for K in range(max(1, first - 4), first + 4):   # split test on both sides of the threshold
        for mode in ("prove", "witness"):
            ref = call(mode, r, K, [])
            if ref == "U": unsup += 1; continue
            tmp = tempfile.mkdtemp(prefix="split_")
            try: sp = solve_split(mode, r, K, None, 0, tmp)
            finally: shutil.rmtree(tmp, ignore_errors=True)
            if sp != ref: print(f"MISMATCH r={r} K={K} mode={mode}: reference {ref}, split {sp}"); sys.exit(1)
            tot += 1; yes += ref == "Y"; no += ref == "N"
    print(f"r={r}: first K with a representation = {first}  (so far: {tot} instances, {stats['split']} splits, {stats['subs']} sub-problems)", flush=True)
print(f"split test seed={seed}: {tot} instances agree with the reference ({yes} feasible, {no} infeasible), {stats['split']} splits into {stats['subs']} sub-problems (max recursion depth {stats['maxdepth']}, {stats['cont']} continuations of a parent after a partial split), {unsup} unsupported, 0 mismatches")
