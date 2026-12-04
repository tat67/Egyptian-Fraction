#!/usr/bin/env python3
"""Consistency check of a re-rooting ledger (runs/rr_driver.py).   usage: rr_verify.py DIR [--pack]

Checks, for the claim "instance infeasible":
  1. every task has status "closed" and its final solver result is a NONE line (or it was closed because
     all of its open nodes were handed to sub-tasks, which is recorded in the result text),
  2. no task is "found"/"error"/"open",
  3. for every task the weights of its children add up to the weight it handed over ("moved"),
  4. the closed weights add up to 1:  sum over tasks of absw * (1 - moved) = 1,
  5. every task except t0 has its fix file (in fix/ or in fix.tar.xz) -- the definition of the sub-problem,
  6. every solver call recorded in runs.csv ended with exit status 0.
With --pack the fix files are packed into fix.tar.xz (sorted, deterministic) and a SHA-256 list is written.
The check is about the bookkeeping only; the mathematical content is in the solver runs themselves
(see NOTES.md section 7 for why a complete ledger is a proof)."""
import sys, os, json, csv, hashlib, tarfile, io

def main():
    d = sys.argv[1]; pack = "--pack" in sys.argv
    st = json.load(open(os.path.join(d, "state.json")))
    T = st["tasks"]; ok = True
    def bad(msg):
        nonlocal ok
        ok = False; print("FAIL:", msg)
    names = set()
    tarp = os.path.join(d, "fix.tar.xz")
    if os.path.exists(tarp):
        with tarfile.open(tarp) as tf:
            names = {os.path.basename(m.name) for m in tf.getmembers()}
    tot = 0.0; nclosed = 0
    for tid, t in T.items():
        if t["status"] != "closed":
            bad(f"{tid} has status {t['status']}"); continue
        nclosed += 1
        if " NONE " not in t["result"] and "all open nodes handed to sub-tasks" not in t["result"]:
            bad(f"{tid}: result is not a NONE line: {t['result'][:80]}")
        cw = sum(T[c]["relw"] for c in t["children"])
        if abs(cw - t["moved"]) > 1e-12:
            bad(f"{tid}: children weights {cw} != moved {t['moved']}")
        for c in t["children"]:
            if T[c]["parent"] != tid: bad(f"{c}: parent mismatch")
            if abs(T[c]["absw"] - t["absw"] * T[c]["relw"]) > 1e-15 * max(1.0, t["absw"]): bad(f"{c}: absolute weight mismatch")
        tot += t["absw"] * (1.0 - t["moved"])
        if tid != "t0":
            fn = os.path.join(d, t["fix"])
            if not os.path.exists(fn) and os.path.basename(fn) not in names:
                bad(f"{tid}: fix file missing")
    if abs(tot - 1.0) > 1e-9:
        bad(f"closed weights add up to {tot!r}, not 1")
    calls = 0; cpu = 0.0
    with open(os.path.join(d, "runs.csv")) as f:
        for r in csv.DictReader(f):
            calls += 1; cpu += float(r["user_cpu_seconds"]) + float(r["sys_cpu_seconds"])
            if r["exit_status"] != "0": bad(f"solver call of {r['task']} ended with exit status {r['exit_status']}")
    if st.get("found"): bad("a witness was found: " + json.dumps(st["found"]))
    print(f"n={st['n']} K={st['K']}: tasks={len(T)} closed={nclosed} solver calls={calls} cpu={cpu:.0f}s closed weight={tot:.12f}")
    if pack:
        fd = os.path.join(d, "fix")
        files = sorted(os.listdir(fd), key=lambda x: int(x[1:].split(".")[0])) if os.path.isdir(fd) else []
        if files:
            with open(os.path.join(d, "fix.sha256"), "w") as hf, tarfile.open(tarp, "w:xz") as tf:
                for fn in files:
                    data = open(os.path.join(fd, fn), "rb").read()
                    hf.write(f"{hashlib.sha256(data).hexdigest()}  {fn}\n")
                    ti = tarfile.TarInfo("fix/" + fn); ti.size = len(data); ti.mtime = 0
                    tf.addfile(ti, io.BytesIO(data))
            print(f"packed {len(files)} fix files into {tarp} ({os.path.getsize(tarp)} bytes)")
    print("LEDGER OK: every task is closed with NONE and the weights add up to 1 -> instance infeasible" if ok else "LEDGER NOT COMPLETE")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
