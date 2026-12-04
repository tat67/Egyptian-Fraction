#!/usr/bin/env python3
"""Gap calibration: for N in a range, run `ef witness n N` (time-boxed) and print the root gap
(in element units 1/N), the outcome and the node count.  Used to see how the root gap relates to
feasibility on the solved cases.  usage: gap_calibration.py <ef> n Nlo Nhi [tlimit] [threads]"""
import subprocess, sys, re
ef, n, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
tl = sys.argv[5] if len(sys.argv) > 5 else "20"
th = sys.argv[6] if len(sys.argv) > 6 else "1"
for N in range(lo, hi + 1):
    p = subprocess.run([ef, "witness", str(n), str(N), "threads=" + th, "tlimit=" + tl], capture_output=True, text=True)
    out = p.stdout.strip().split("\n")[-1] if p.stdout.strip() else ""
    gaps = re.findall(r"root round \d+: gap=(-?[\d.]+)", p.stderr)
    g0 = gaps[0] if gaps else "-"
    g1 = gaps[-1] if gaps else "-"
    if "FOUND" in out: res = "FOUND"
    elif "UNDECIDED" in out: res = "UNDECIDED"
    elif "NONE" in out: res = "NONE " + out[out.find("NONE") + 4:][:60].strip()
    else: res = out[:60]
    m = re.search(r"nodes=(\d+)", out)
    print(f"n={n} N={N} gap_first={g0} gap_last={g1} nodes={m.group(1) if m else '-'} {res}", flush=True)
