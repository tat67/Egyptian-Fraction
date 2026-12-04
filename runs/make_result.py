#!/usr/bin/env python3
"""Write RESULT.md from runs/RESULT.template.md.

Fills in: the n = 11 upper bound (from witness_a11.txt), the list of other verified n = 11 witnesses
(a101877/fast/witnesses/n11_N*.txt), the hand-written table rows runs/result_rows_n11.md, and the
"Resource usage" section (time stamps from runs/milestones.json, CPU from runs/cpu_time.csv, tokens
from runs/token_usage.py).   usage: python3 runs/make_result.py [JOB_END_UTC]
Without JOB_END_UTC the usage section says "job still running" and uses the current time."""
import csv, datetime, glob, json, os, re, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(here)
def ts(s): return datetime.datetime.strptime(s[:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=datetime.timezone.utc)
def hms(sec):
    sec = int(round(sec)); return f"{sec // 3600} h {sec % 3600 // 60:02d} min {sec % 60:02d} s"
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
end = sys.argv[1] if len(sys.argv) > 1 else None
ms = json.load(open(os.path.join(here, "milestones.json")))
w11 = [int(x) for x in open(os.path.join(root, "witness_a11.txt")).read().split()]
ub = max(w11)
others = sorted(int(re.search(r"n11_N(\d+)\.txt", f).group(1)) for f in glob.glob(os.path.join(root, "a101877/fast/witnesses/n11_N*.txt")))
others = [x for x in others if x != ub]
rows = open(os.path.join(here, "result_rows_n11.md")).read().strip()

# ---- CPU
tot = {}; nrows = 0; est = 0.0
with open(os.path.join(here, "cpu_time.csv")) as f:
    for r in csv.DictReader(f, skipinitialspace=True):
        try: ph = r["phase"]; w = float(r["wall_seconds"]); c = float(r["user_cpu_seconds"]) + float(r["sys_cpu_seconds"])
        except Exception: continue
        t = tot.setdefault(ph, [0, 0.0, 0.0]); t[0] += 1; t[1] += w; t[2] += c; nrows += 1
        if "ESTIMATE" in (r.get("command") or ""): est += c
label = {"1": "Phase 1 (gates, benchmarks)", "2": "Phase 2, n = 10", "2-n11": "Phase 2, n = 11"}
cpu = "| computations | recorded runs | cpu seconds (user+sys) | cpu hours |\n|---|---|---|---|\n"
gc = 0.0
for ph in sorted(tot):
    n, w, c = tot[ph]; gc += c
    cpu += f"| {label.get(ph, ph)} | {n} | {c:.0f} | {c / 3600:.2f} |\n"
cpu += f"| **total** | {nrows} | {gc:.0f} | **{gc / 3600:.2f}** |\n"

# ---- tokens
tok = subprocess.run([sys.executable, os.path.join(here, "token_usage.py"), "--md"], capture_output=True, text=True).stdout.strip()

start = ms["job_start"]; e = end or now
wall = (ts(e) - ts(start)).total_seconds()
u = []
u.append("All times UTC; the container's local time zone is UTC, so local time = UTC.\n")
u.append("| event | UTC |\n|---|---|")
u.append(f"| Job start (= Phase 1 start) | {start} |")
for name, t in ms["events"]:
    u.append(f"| {name} | {t} |")
u.append(f"| {'Job end' if end else 'Job still running; this section generated at'} | {e} |")
u.append("")
u.append(f"**Total elapsed wall time: {hms(wall)}** (job start to job end).  The job ran in one session without "
         "interruption, so the wall time excluding gaps between sessions is the same.")
u.append("")
u.append("Wall time per phase:\n")
u.append("| phase | from | to | wall time |\n|---|---|---|---|")
for name, a, b in ms["phases"]:
    b2 = b or e
    u.append(f"| {name} | {a} | {b2} | {hms((ts(b2) - ts(a)).total_seconds())} |")
u.append("")
u.append("n = 10 and n = 11 were interleaved on the 4 cores (NOTES.md §5, §8), so the wall-clock split of Phase 2 "
         "follows where the main effort was; the CPU table below separates the two exactly by run.")
u.append("")
u.append("### CPU time of the heavy computations\n")
u.append("From `runs/cpu_time.csv` (one row per run: `getrusage` of the child process, written by `runs/timed.py` or by "
         "the driver; per solver call of the ledgers: `runs/n*/rr*/runs.csv`).\n")
u.append(cpu)
u.append(f"Of this, {est:.0f} cpu-s are marked estimates for chunks that were stopped by hand before their record was "
         "written.  Machine: 4 cores.")
u.append("")
u.append("### Tokens and estimated credit usage\n")
u.append("From the session transcript (`runs/token_usage.py`, which reads the JSONL transcript(s) of this job under "
         "`~/.claude/projects/`, de-duplicated by message id).  The last API calls of the job (those after this file "
         "was written) cannot be included; `python3 runs/token_usage.py` gives the figure at any later time.\n")
u.append(tok)
u.append("")
u.append("**The cost figures are estimated credit usage, not a bill.  The authoritative figure is the account's "
         "usage / billing page.**")
s = open(os.path.join(here, "RESULT.template.md")).read()
s = s.replace("@@A11UB@@", str(ub)).replace("@@A11CARD@@", str(len(w11)))
s = s.replace("@@A11LIST@@", ", ".join(str(x) for x in others) if others else "–")
s = s.replace("@@A11ROWS@@", rows).replace("@@USAGE@@", "\n".join(u))
open(os.path.join(root, "RESULT.md"), "w").write(s)
print(f"RESULT.md written: a(11) upper bound {ub} ({len(w11)} elements); cpu total {gc / 3600:.2f} h; wall {hms(wall)}")
