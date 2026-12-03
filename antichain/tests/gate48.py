#!/usr/bin/env python3
"""Gate at real scale: the 48-term semiprime solutions of ../solutions48.txt (620 sets, found by an independent program).

  shape 48+0:  ./padic_search 1140 48 0 --semi             must return exactly the sets with all elements <= 1140
  shape 47+1:  ./padic_search 1140 48 1 --semi --nprimes 2 must return exactly the sets with one element > 1140
               (n restricted to two primes; without the restriction the engine also returns sets whose large element is
                not a semiprime, which the semiprime list cannot contain)
  the 47+1 shape is run twice: M-first search (2.4/2.5) and root-list mode (--rootlist, 2.10)
usage: gate48.py [threads]
"""
import re
import subprocess
import sys

L = 1140
threads = sys.argv[1] if len(sys.argv) > 1 else "4"
known = []
for line in open("../solutions48.txt"):
    m = re.match(r"#\s*(\d+)\s*:\s*(.*)", line)
    if not m:
        continue
    nums = [int(x) for x in re.findall(r"\d+", m.group(2).split("|")[0].split(";")[0])]
    if len(nums) >= 48:
        known.append(tuple(sorted(nums[:48])))
known = sorted(set(known))
print("known 48-term semiprime solutions read:", len(known))
ok = len(known) == 620
for J, extra in ((0, []), (1, ["--nprimes", "2"]), (1, ["--nprimes", "2", "--rootlist"])):
    want = {s for s in known if sum(1 for t in s if t > L) == J}
    res = subprocess.run(["./padic_search", str(L), "48", str(J), "--semi", "--threads", threads, "--budget", "5"] + extra, capture_output=True, text=True)
    got = {tuple(sorted(int(x) for x in l.split()[1:])) for l in res.stdout.splitlines() if l.startswith("SOL")}
    complete = any(l.startswith("RESULT") and "complete=1" in l for l in res.stdout.splitlines())
    good = got == want and complete
    ok = ok and good
    print("shape %d+%d%s: expected %d sets, engine found %d, identical=%s, complete=%s" % (48 - J, J, " (root list)" if "--rootlist" in extra else "", len(want), len(got), got == want, complete))
print("GATE48", "PASS" if ok else "FAIL")
