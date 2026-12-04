#!/usr/bin/env python3
"""Run a command, measure wall and CPU time of the whole process tree with getrusage(RUSAGE_CHILDREN)
and append one row to runs/cpu_time.csv.   usage: runs/timed.py RUN_ID [phase=NAME] -- command args...
stdout/stderr of the command are passed through.  The exit status is that of the command."""
import sys, os, time, resource, subprocess, datetime, csv
args = sys.argv[1:]
sep = args.index("--"); run_id = args[0]; phase = ""
for a in args[1:sep]:
    if a.startswith("phase="): phase = a[6:]
cmd = args[sep + 1:]
here = os.path.dirname(os.path.abspath(__file__)); fn = os.path.join(here, "cpu_time.csv")
t0 = time.time(); s0 = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
rc = subprocess.call(cmd)
r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
t1 = time.time(); s1 = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
new = not os.path.exists(fn)
with open(fn, "a", newline="") as f:
    w = csv.writer(f)
    if new: w.writerow(["run_id", "phase", "start_utc", "end_utc", "wall_seconds", "user_cpu_seconds", "sys_cpu_seconds", "exit_status", "command"])
    w.writerow([run_id, phase, s0, s1, f"{t1 - t0:.1f}", f"{r1.ru_utime - r0.ru_utime:.1f}", f"{r1.ru_stime - r0.ru_stime:.1f}", rc, " ".join(cmd)])
sys.exit(rc)
