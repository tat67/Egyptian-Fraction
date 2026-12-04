#!/usr/bin/env python3
"""Refresh the generated tail of runs/usage.md (token table + CPU totals).
Everything from the line '## Token usage' on is regenerated; the hand-written head (job start,
milestones) is kept.  usage: python3 runs/refresh_usage.py"""
import csv, os, subprocess, sys, datetime
root = os.path.dirname(os.path.abspath(__file__))
path = os.path.join(root, "usage.md")
head = open(path).read().split("## Token usage")[0].rstrip() + "\n\n"
tok = subprocess.run([sys.executable, os.path.join(root, "token_usage.py"), "--md"],
                     capture_output=True, text=True).stdout.strip()
tot = {}
rows = 0
with open(os.path.join(root, "cpu_time.csv")) as f:
    for r in csv.DictReader(f, skipinitialspace=True):
        try:
            ph = r["phase"]; w = float(r["wall_seconds"]); u = float(r["user_cpu_seconds"]); s = float(r["sys_cpu_seconds"])
        except Exception:
            continue
        t = tot.setdefault(ph, [0, 0.0, 0.0]); t[0] += 1; t[1] += w; t[2] += u + s; rows += 1
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
out = head + "## Token usage (refreshed at every milestone)\n\n" + tok + "\n\n"
out += "## CPU time of the heavy computations (from runs/cpu_time.csv, getrusage of each run)\n\n"
out += "As of %s; %d recorded runs.\n\n| phase label | runs | wall seconds | cpu seconds (user+sys) | cpu hours |\n|---|---|---|---|---|\n" % (now, rows)
gw = gc = 0.0
for ph in sorted(tot):
    n, w, c = tot[ph]; gw += w; gc += c
    out += "| %s | %d | %.0f | %.0f | %.2f |\n" % (ph, n, w, c, c / 3600)
out += "| TOTAL | %d | %.0f | %.0f | %.2f |\n" % (rows, gw, gc, gc / 3600)
out += ("\nPhase labels: 1 = Phase 1 (gates, benchmarks), 2 = Phase 2 n = 10, 2-n11 = Phase 2 n = 11.  Short development\n"
        "experiments (a few seconds to minutes each, run directly from the shell) are not all in the csv; see RESULT.md.\n")
open(path, "w").write(out)
print(out[-900:])
