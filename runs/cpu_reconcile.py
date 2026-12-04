#!/usr/bin/env python3
"""Make runs/cpu_time.csv complete for the re-rooting ledgers.
The driver appends one row per invocation when the invocation ends; an invocation that was stopped
with kill has no row although its solver calls are recorded (with their CPU time) in DIR/runs.csv.
For every ledger this script compares the CPU sum of DIR/runs.csv with the sum of the rows of
cpu_time.csv that belong to DIR and appends one correction row for the difference.  Idempotent.
usage: python3 runs/cpu_reconcile.py"""
import csv, os, glob, datetime
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(here)
fn = os.path.join(here, "cpu_time.csv")
rows = list(csv.DictReader(open(fn)))
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
for d in sorted(glob.glob(os.path.join(here, "n*", "rr*"))):
    rc = os.path.join(d, "runs.csv")
    if not os.path.exists(rc): continue
    rel = os.path.relpath(d, root)
    u = s = w = 0.0; first = last = None
    for r in csv.DictReader(open(rc)):
        u += float(r["user_cpu_seconds"]); s += float(r["sys_cpu_seconds"]); w += float(r["wall_seconds"])
        first = first or r["end_utc"]; last = r["end_utc"]
    have_u = sum(float(r["user_cpu_seconds"]) for r in rows if f"run {rel} " in r["command"])
    have_s = sum(float(r["sys_cpu_seconds"]) for r in rows if f"run {rel} " in r["command"])
    du, ds = u - have_u, s - have_s
    if du + ds > 1.0:
        phase = "2-n11" if "/n11/" in d else "2"
        with open(fn, "a", newline="") as f:
            csv.writer(f).writerow([f"{os.path.basename(d)}_reconcile_{now}", phase, first, last, "0.0", f"{du:.1f}", f"{ds:.1f}", 0,
                                    f"runs/rr_driver.py run {rel} (correction row: solver calls of invocations that were stopped before writing their row; see runs.csv there)"])
        print(f"{rel}: added {du + ds:.0f} cpu-s")
    else:
        print(f"{rel}: complete ({u + s:.0f} cpu-s)")
