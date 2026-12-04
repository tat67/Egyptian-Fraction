#!/usr/bin/env python3
"""Re-rooting driver for one (n, K) instance of the A101877 search (see NOTES.md, section 7).

The exhaustive search for W(n, K) is organised as a tree of *tasks*.  Task t0 is the ordinary search
(its model and checkpoint).  Whenever a task cannot be finished within its time slice, its shallow
("heavy") open nodes are written as fix files (solver option dumpfix=/dumprel=) and become new tasks:
independent sub-problems "is there a canonical solution that satisfies these fixings?", solved by the
same exact solver started from scratch with fixfile= (new root bound, new option lists, new joins).
The deep ("light") open nodes stay in the parent task, which is continued.

  instance infeasible  <=>  every task ends with NONE  (and no task ends with FOUND)

The ledger (state.json) records for every task its parent, its weight, the fix file that defines it,
its result line and its CPU time; runs.csv has one row per solver call.  Every solver call is short
and all state is written after each call, so the driver can be killed and restarted at any time.

usage:
  rr_driver.py init  DIR n K MAINPREFIX      (MAINPREFIX.model / .ckpt of the ordinary search are copied; "-" = start from scratch)
  rr_driver.py run   DIR [budget=SEC] [workers=4] [slice=60] [rel=4] [cont=3] [ef=PATH] [rootiters=1500] [relcache=FILE] [order=dive|newest|probe] [nosplit=0|1] [maxlevel=L] [extra=opt=v,opt=v] [runid=ID] [phase=2]
  rr_driver.py status DIR
"""
import sys, os, json, time, subprocess, threading, shutil, glob, datetime, csv, gzip

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

def utc():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

def load_state(d):
    with open(os.path.join(d, "state.json")) as f:
        return json.load(f)

def save_state(d, st):
    tmp = os.path.join(d, "state.json.tmp")
    with open(tmp, "w") as f:
        json.dump(st, f, indent=0)
    os.replace(tmp, os.path.join(d, "state.json"))

def own_done(t):
    """fraction of the task's own tree that is closed (excluding what was handed to child tasks)"""
    if t["status"] == "closed":
        return 1.0 - t["moved"]
    return max(0.0, (t["done"] or 0.0) - t["moved"])

def summary(st):
    tasks = st["tasks"].values()
    tot = sum(t["absw"] * own_done(t) for t in tasks)
    nopen = sum(1 for t in tasks if t["status"] in ("open", "running"))
    nclosed = sum(1 for t in tasks if t["status"] == "closed")
    cpu = sum(t["cpu"] for t in tasks)
    return tot, nopen, nclosed, cpu

def cmd_init(d, n, K, mainprefix):
    os.makedirs(os.path.join(d, "work"), exist_ok=True)
    os.makedirs(os.path.join(d, "fix"), exist_ok=True)
    os.makedirs(os.path.join(d, "logs"), exist_ok=True)
    if os.path.exists(os.path.join(d, "state.json")):
        sys.exit("state.json exists already -- refusing to re-initialise")
    fresh = (mainprefix == "-" or mainprefix.startswith("fix:"))   # "-": no earlier search; t0 is the whole instance, built by the first solver call
    done0 = None; fix0 = None
    if mainprefix.startswith("fix:"):    # "fix:FILE": t0 is the sub-problem defined by a fix file (used for policy benchmarks on recorded sub-problems)
        shutil.copyfile(mainprefix[4:], os.path.join(d, "fix", "t0.fix")); fix0 = os.path.join("fix", "t0.fix")
    if not fresh:
        for ext in ("model", "ckpt"):
            shutil.copyfile(f"{mainprefix}.{ext}", os.path.join(d, "work", f"t0.{ext}"))
        import struct
        with open(f"{mainprefix}.ckpt", "rb") as f:
            hdr = f.read(64 + 24)
        done0 = struct.unpack("<3d", hdr[64:88])[0]          # done fraction of the ordinary search (checkpoint header)
    with open(os.path.join(d, "runs.csv"), "w", newline="") as f:
        csv.writer(f).writerow(["task", "end_utc", "wall_seconds", "user_cpu_seconds", "sys_cpu_seconds", "exit_status", "solver_args", "result"])
    st = {"n": n, "K": K, "created": utc(), "main_prefix": (None if fresh else os.path.relpath(mainprefix, d)), "next_id": 1, "found": None,
          "pending_dump": None, "invocations": 0,
          "tasks": {"t0": {"id": "t0", "parent": None, "fix": fix0, "absw": 1.0, "relw": 1.0, "level": 0, "depth": 0, "free": None,
                           "status": "open", "runs": 0, "done": done0, "done_prev": done0, "moved": 0.0, "split_first": not fresh,
                           "result": "", "cpu": 0.0, "wall": 0.0, "children": []}}}
    save_state(d, st)
    print("initialised", d)

class Driver:
    def __init__(self, d, opts):
        self.d = d
        self.st = load_state(d)
        self.lock = threading.Lock()
        self.dump_lock = threading.Lock()      # one dump at a time (keeps the crash-recovery protocol simple)
        self.stop = False
        self.reason = ""
        self.budget = float(opts.get("budget", 480))
        self.workers = int(opts.get("workers", 4))
        self.slice = float(opts.get("slice", 60))
        self.rel = int(opts.get("rel", 4))
        self.cont = float(opts.get("cont", 3))
        self.rootiters = int(opts.get("rootiters", 1500))
        self.ef = opts.get("ef", os.path.join(ROOT, "a101877", "fast", "ef"))
        self.order = opts.get("order", "dive")          # task order: "dive" (global depth-first), "newest" or "probe"
        self.nosplit = opts.get("nosplit", "0") == "1"   # nosplit=1: never hand nodes to new sub-tasks (tasks continue in-tree)
        self.maxlevel = int(opts.get("maxlevel", "1000000"))   # tasks at re-rooting level >= maxlevel are not split further
        self.extra = [a for a in opts.get("extra", "").split(",") if a]   # extra solver options for every call (e.g. nodom=1,nocanon=1)
        self.relcache = opts.get("relcache", "")       # relation cache of the instance (solver option relcache=)
        self.t0 = time.time()
        self.cpu_user = 0.0
        self.cpu_sys = 0.0
        self.calls = 0
        self.log = open(os.path.join(d, "driver.log"), "a")
        self.recover()

    # ---------------------------------------------------------------- helpers
    def say(self, msg):
        line = f"{utc()} {msg}"
        self.log.write(line + "\n"); self.log.flush()
        print(line, flush=True)

    def prefix(self, tid):
        return os.path.join(self.d, "work", tid)

    def recover(self):
        st = self.st
        pd = st.get("pending_dump")
        if pd:   # a dump was in progress when the driver died: restore the parent's checkpoint, drop the partial dump
            bak = self.prefix(pd) + ".ckpt.bak"
            if os.path.exists(bak):
                os.replace(bak, self.prefix(pd) + ".ckpt")
            shutil.rmtree(os.path.join(self.d, "fix", "tmp_" + pd), ignore_errors=True)
            st["pending_dump"] = None
            self.say(f"recovered an interrupted dump of {pd}")
        for b in glob.glob(os.path.join(self.d, "work", "*.ckpt.bak")):
            os.remove(b)
        for t in st["tasks"].values():
            if t["status"] == "running":
                t["status"] = "open"
        save_state(self.d, st)

    def call(self, tid, args, logname):
        """run the solver; returns (stdout, exit code, user cpu, sys cpu, wall)"""
        cmd = [self.ef, "witness", str(self.st["n"]), str(self.st["K"])] + args
        t0 = time.time()
        with open(os.path.join(self.d, "logs", logname), "a") as lf:
            lf.write(f"# {utc()} {' '.join(cmd)}\n"); lf.flush()
            p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=lf, text=True)
            out = p.stdout.read()
            _, status, ru = os.wait4(p.pid, 0)
            p.returncode = os.waitstatus_to_exitcode(status)
        wall = time.time() - t0
        with self.lock:
            self.cpu_user += ru.ru_utime; self.cpu_sys += ru.ru_stime; self.calls += 1
            with open(os.path.join(self.d, "runs.csv"), "a", newline="") as f:
                csv.writer(f).writerow([tid, utc(), f"{wall:.1f}", f"{ru.ru_utime:.1f}", f"{ru.ru_stime:.1f}", p.returncode,
                                        os.path.basename(self.ef) + " " + " ".join(a for a in args if not a.startswith("out=")), out.strip()[:200].split(" S=")[0]])
        return out, p.returncode, ru.ru_utime, ru.ru_stime, wall

    def gdepth(self, t):
        """depth of the task's root node in the global search tree (sum of the node depths along the ancestry)"""
        T = self.st["tasks"]; g = 0
        while t is not None:
            g += t["depth"]; t = T[t["parent"]] if t["parent"] else None
        return g

    def pick(self):
        st = self.st; T = st["tasks"]
        cand = [t for t in T.values() if t["status"] == "open"]
        if not cand:
            return None
        if self.order == "probe":
            # witness hunting: every open task gets one slice before any task gets a second one (a preferred dive
            # into every open sibling of the search path = limited-discrepancy order); shallow tasks first.
            return min(cand, key=lambda t: (t["runs"], self.gdepth(t), int(t["id"][1:])))
        if self.order == "newest":
            # most recently created first (depth-first over the task tree)
            cand.sort(key=lambda t: int(t["id"][1:]))
            return cand[-1]
        # "dive": global depth-first order.  A task that has handed over its shallow nodes continues below them, so its
        # position is the depth of its deepest child + 1; a fresh task sits at the depth of its root node.  The deepest
        # position is served first: the search follows the preferred dive and backs up gradually (best for finding
        # a witness; for a proof the order is irrelevant).
        def key(t):
            below = max((T[c]["depth"] for c in t["children"]), default=-1) + 1
            return (self.gdepth(t) + below, int(t["id"][1:]))
        return max(cand, key=key)

    def fail(self, tid, msg):
        with self.lock:
            self.st["tasks"][tid]["status"] = "error"
            self.st["tasks"][tid]["result"] = msg[:300]
            save_state(self.d, self.st)
            self.stop = True; self.reason = f"ERROR in {tid}: {msg[:200]}"
        self.say(self.reason)

    # ---------------------------------------------------------------- one task step
    def split(self, tid):
        """hand the heavy open nodes of task tid to new tasks; returns (number of children, remaining open nodes)"""
        with self.dump_lock:
            return self._split(tid)

    def _split(self, tid):
        st = self.st; t = st["tasks"][tid]
        pre = self.prefix(tid); tmpd = os.path.join(self.d, "fix", "tmp_" + tid)
        with self.lock:
            shutil.rmtree(tmpd, ignore_errors=True); os.makedirs(tmpd)
            shutil.copyfile(pre + ".ckpt", pre + ".ckpt.bak")
            st["pending_dump"] = tid if st["pending_dump"] is None else st["pending_dump"]
            if st["pending_dump"] != tid:
                # only one dump may be pending at a time (keeps the recovery protocol simple)
                os.remove(pre + ".ckpt.bak"); shutil.rmtree(tmpd, ignore_errors=True)
                return None
            save_state(self.d, st)
        out, rc, u, s, w = self.call(tid, [f"out={pre}", f"dumpfix={tmpd}", f"dumprel={self.rel}", "threads=1", "quiet=1"] + self.extra, tid + ".log")
        lines = [l for l in out.splitlines() if l.startswith("node ")]
        last = [l for l in out.splitlines() if l.startswith("dumped=")]
        if rc != 0 or len(last) != 1 or int(last[0].split("dumped=")[1].split()[0]) != len(lines):
            self.fail(tid, "dump failed: " + out[:200]); return None
        remaining = int(last[0].split("remaining=")[1].split()[0])
        moved = float(last[0].split("moved_weight=")[1].split()[0])
        with self.lock:
            kids = []
            for l in lines:
                f = dict(kv.split("=", 1) for kv in l.split()[2:])
                cid = f"t{st['next_id']}"; st["next_id"] += 1
                dst = os.path.join(self.d, "fix", cid + ".fix")
                os.replace(f["file"], dst)
                relw = float(f["weight"])
                st["tasks"][cid] = {"id": cid, "parent": tid, "fix": os.path.relpath(dst, self.d), "absw": t["absw"] * relw, "relw": relw,
                                    "level": t["level"] + 1, "depth": int(f["depth"]), "free": int(f["free"]), "status": "open", "runs": 0,
                                    "done": None, "done_prev": None, "moved": 0.0, "split_first": False, "result": "", "cpu": 0.0, "wall": 0.0,
                                    "children": []}
                kids.append(cid)
            t["children"] += kids
            t["moved"] += moved
            t["cpu"] += u + s; t["wall"] += w
            if t["done"] is not None:
                t["done"] += moved          # the checkpoint books the moved weight as done
            t["done_prev"] = t["done"]
            if remaining == 0:
                t["status"] = "closed"; t["result"] += " | all open nodes handed to sub-tasks"
                for ext in ("model", "ckpt"):
                    if os.path.exists(pre + "." + ext): os.remove(pre + "." + ext)
            st["pending_dump"] = None
            save_state(self.d, st)
            if os.path.exists(pre + ".ckpt.bak"): os.remove(pre + ".ckpt.bak")
            shutil.rmtree(tmpd, ignore_errors=True)
        self.say(f"{tid} split: {len(kids)} sub-tasks ({kids[0] if kids else '-'}..), {remaining} open nodes kept, moved weight {moved:.4g}")
        return len(kids), remaining

    def step(self, tid, threads=1):
        st = self.st; t = st["tasks"][tid]; pre = self.prefix(tid)
        if t.get("split_first"):
            with self.lock:
                t["split_first"] = False
            if t["done"] is None:
                t["done"] = 0.0
            r = self.split(tid)
            if r is None and not self.stop:
                with self.lock: t["split_first"] = True
            return
        args = [f"out={pre}", f"threads={threads}", f"slimit={self.slice}"]
        if t["fix"]:
            args.append(f"rootiters={self.rootiters}")      # sub-problems; the whole instance (t0 from scratch) keeps the solver default
        if t["fix"]:
            args.append("fixfile=" + os.path.join(self.d, t["fix"]))
        if self.relcache:
            args.append("relcache=" + self.relcache)
        args += self.extra
        out, rc, u, s, w = self.call(tid, args, tid + ".log")
        res = out.strip().splitlines()[-1] if out.strip() else ""
        with self.lock:
            t["cpu"] += u + s; t["wall"] += w; t["runs"] += 1
            t["result"] = res.split(" S=")[0][:300]
        if rc != 0:
            self.fail(tid, f"exit code {rc}: {res[:200]}"); return
        if " FOUND " in res:
            S = res.split(" S=")[1].strip()
            wf = os.path.join(self.d, "witness_found.txt")
            with open(wf, "w") as f:
                f.write("\n".join(S.split(",")) + "\n")
            with self.lock:
                t["status"] = "found"; st["found"] = {"task": tid, "file": os.path.relpath(wf, self.d), "utc": utc()}
                save_state(self.d, st)
                self.stop = True; self.reason = f"FOUND in task {tid}"
            self.say(f"{tid} FOUND a witness -> {wf}")
            return
        if " NONE " in res:
            with self.lock:
                t["status"] = "closed"; t["done"] = 1.0
                save_state(self.d, st)
            for ext in ("model", "ckpt"):
                if os.path.exists(pre + "." + ext): os.remove(pre + "." + ext)
            tot, nopen, nclosed, cpu = summary(st)
            self.say(f"{tid} closed (w={t['absw']:.3g} lvl={t['level']} free={t['free']} cpu={t['cpu']:.0f}s): {res.split('mode=witness ')[-1][:90]} | open={nopen} closed={nclosed} done={tot:.6f}")
            return
        if " UNDECIDED " in res:
            done = float(res.split("done=")[1].split()[0]); nopen_nodes = int(res.split("open=")[1].split()[0])
            with self.lock:
                prev = t["done"] if t["done"] is not None else 0.0
                t["done"] = done
                save_state(self.d, st)
            prog = done - prev; rem = 1.0 - done
            if nopen_nodes == 0 or self.nosplit or t["level"] >= self.maxlevel or (prog > 0 and rem <= self.cont * prog):
                self.say(f"{tid} continues in-tree (done {prev:.3f} -> {done:.3f}, open nodes {nopen_nodes})")
                return
            r = self.split(tid)
            if r is None and not self.stop:
                self.say(f"{tid}: split postponed (another dump pending)")
            return
        self.fail(tid, "unexpected solver output: " + res[:200])

    def worker(self):
        while True:
            with self.lock:
                if self.stop:
                    return
                if time.time() - self.t0 > self.budget:
                    return
                if os.path.exists(os.path.join(self.d, "STOP")):      # graceful stop: finish the running solver calls and end
                    return
                t = self.pick()
                if t is None:
                    busy = any(x["status"] == "running" for x in self.st["tasks"].values())
                    if not busy:
                        return
                else:
                    t["status"] = "running"
                    save_state(self.d, self.st)
            if t is None:
                time.sleep(1.0); continue
            try:
                self.step(t["id"])
            except Exception as e:      # noqa
                self.fail(t["id"], f"driver exception {e!r}")
            with self.lock:
                if t["status"] == "running":
                    t["status"] = "open"
                save_state(self.d, self.st)

    def run(self, runid, phase):
        s0 = utc()
        self.st["invocations"] += 1
        if self.relcache and not os.path.exists(self.relcache):
            # the relation cache is written by the first solver call that builds a model: do that call alone, with all threads
            first = None
            for t in sorted(self.st["tasks"].values(), key=lambda t: -int(t["id"][1:])):
                if t["status"] == "open" and not t.get("split_first") and not os.path.exists(self.prefix(t["id"]) + ".model"):
                    first = t; break
            if first is None:      # only t0 (or tasks with a model) are open: split t0 first, then retry
                for t in self.st["tasks"].values():
                    if t["status"] == "open" and t.get("split_first"):
                        t["status"] = "running"; self.step(t["id"]); t["status"] = "open" if t["status"] == "running" else t["status"]
                for t in sorted(self.st["tasks"].values(), key=lambda t: -int(t["id"][1:])):
                    if t["status"] == "open" and not os.path.exists(self.prefix(t["id"]) + ".model"):
                        first = t; break
            if first is not None:
                self.say(f"building the relation cache {self.relcache} with task {first['id']} ({self.workers} threads)")
                first["status"] = "running"; save_state(self.d, self.st)
                self.step(first["id"], threads=self.workers)
                if first["status"] == "running": first["status"] = "open"
                save_state(self.d, self.st)
        th = [threading.Thread(target=self.worker) for _ in range(self.workers)]
        for x in th: x.start()
        for x in th: x.join()
        tot, nopen, nclosed, cpu = summary(self.st)
        wall = time.time() - self.t0
        stopf = os.path.join(self.d, "STOP")
        if os.path.exists(stopf):
            os.remove(stopf); self.reason = self.reason or "STOP file"
        state = "PROOF COMPLETE: every task closed (instance infeasible)" if (nopen == 0 and not self.st["found"] and not self.stop) else (self.reason or "budget reached")
        self.say(f"invocation end: {state}; tasks open={nopen} closed={nclosed} total={len(self.st['tasks'])} done={tot:.6f} "
                 f"cpu(this invocation)={self.cpu_user + self.cpu_sys:.0f}s wall={wall:.0f}s calls={self.calls} cpu(all tasks)={cpu:.0f}s")
        save_state(self.d, self.st)
        if runid:
            fn = os.path.join(HERE, "cpu_time.csv")
            with open(fn, "a", newline="") as f:
                csv.writer(f).writerow([runid, phase, s0, utc(), f"{wall:.1f}", f"{self.cpu_user:.1f}", f"{self.cpu_sys:.1f}", 0,
                                        f"runs/rr_driver.py run {os.path.relpath(self.d, ROOT)} ({self.calls} solver calls, see runs.csv there)"])

def cmd_status(d):
    st = load_state(d)
    tot, nopen, nclosed, cpu = summary(st)
    print(f"n={st['n']} K={st['K']} tasks={len(st['tasks'])} open={nopen} closed={nclosed} found={st['found']} done={tot:.6f} cpu={cpu:.0f}s")
    lv = {}
    for t in st["tasks"].values():
        a = lv.setdefault(t["level"], [0, 0, 0.0, 0.0]); a[0] += 1; a[1] += t["status"] == "closed"; a[2] += t["cpu"]
        if t["status"] != "closed": a[3] += t["absw"] * (1.0 - own_done(t) - t["moved"]) if t["status"] != "found" else 0.0
    for l in sorted(lv):
        print(f"  level {l}: tasks {lv[l][0]}, closed {lv[l][1]}, cpu {lv[l][2]:.0f}s, open weight {lv[l][3]:.6f}")
    for t in sorted(st["tasks"].values(), key=lambda t: int(t["id"][1:])):
        if t["status"] not in ("closed",):
            print(f"  {t['id']} {t['status']} lvl={t['level']} absw={t['absw']:.3g} free={t['free']} runs={t['runs']} done={t['done']} moved={t['moved']:.4g} cpu={t['cpu']:.0f}s {t['result'][:70]}")

if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    if sys.argv[1] == "init":
        cmd_init(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5])
    elif sys.argv[1] == "status":
        cmd_status(sys.argv[2])
    elif sys.argv[1] == "run":
        opts = dict(a.split("=", 1) for a in sys.argv[3:])
        dr = Driver(sys.argv[2], opts)
        dr.run(opts.get("runid", ""), opts.get("phase", "2"))
    else:
        sys.exit(__doc__)
