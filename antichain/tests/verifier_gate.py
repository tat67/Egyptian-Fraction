#!/usr/bin/env python3
"""Gate for the three verifiers: verify_antichain.py, verify_antichain.cpp, verify_crt.cpp.

Every kind of defect is planted in known solutions (small and very large ones); each verifier must accept exactly the lines
that are valid.  The expected verdict follows from the construction, not from one of the verifiers.
    python3 tests/verifier_gate.py        (from antichain/; compiles the two C++ programs into a temporary directory)
"""
import os, random, re, subprocess, sys, tempfile
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
random.seed(43)
sols = [list(map(int, l.split())) for l in open("solutions_min.txt")]
big = [t for t in sols if max(t) >= 2**128]
base = random.sample(sols, 400) + random.sample(big, min(200, len(big)))
cases = []                                                      # (line, valid?, kind)
def put(t, ok, kind): cases.append((" ".join(map(str, t)), ok, kind))
def repl(t, i, x): u = t[:]; u[i] = x; return u
for n, t in enumerate(base[:]):
    i = random.randrange(43)
    # replacing one element of a solution by a different integer always changes the sum, so all of these are invalid
    put(repl(t, 42, t[42] + 1), False, "largest element + 1")
    put(repl(t, 42, t[42] - 1), False, "largest element - 1")
    put(repl(t, i, t[i] + 2**128), False, "element + 2^128 (128-bit wrap)")
    put(repl(t, i, t[i] + 2**64), False, "element + 2^64")
    put(repl(t, i, t[i] + 2**32), False, "element + 2^32")
    put(repl(t, 42, t[42] * random.choice([2, 3, 1009])), False, "largest element * c")
    put(repl(t, i, t[(i + 1) % 43]), False, "repeated element")
    put(t[:i] + t[i + 1:], False, "42 elements")
    put(t + [t[-1] * 7], False, "44 elements")
    put(repl(t, i, 1), False, "element 1")
    put(repl(t, i, 0), False, "element 0")
    # the sum stays 1 and the size stays 43, only the antichain property fails: 1/a + 1/b = 1/c + 1/d with c | d, c, d not in t
    pairs = [(a, b) for x, a in enumerate(t[:39]) for b in t[x + 1:39]]; random.shuffle(pairs)
    for a, b in pairs:
        cd = [(c, a * b * c // (c * (a + b) - a * b)) for c in range(a * b // (a + b) + 1, 2 * a * b // (a + b) + 1)
              if a * b * c % (c * (a + b) - a * b) == 0]
        cd = [(c, d) for c, d in cd if c < d and d % c == 0 and c not in t and d not in t]
        if cd: put(sorted([x for x in t if x not in (a, b)] + list(cd[0])), False, "sum 1, but not an antichain"); break
seen = set()
for t in base:
    u = t[:]; random.shuffle(u)                                 # order of the elements must not matter
    put(u, tuple(t) not in seen, "valid set (shuffled)" if tuple(t) not in seen else "same set again"); seen.add(tuple(t))
for t in base[:20]: put(t, False, "same set again")
for junk in ("6 10 x 14", "-6 " + " ".join(map(str, sols[0][1:])), "6.0 " + " ".join(map(str, sols[0][1:]))): cases.append((junk, False, "not integers"))
tmp = tempfile.mkdtemp(); fail = 0
for src in ("verify_antichain", "verify_crt"): subprocess.check_call(["g++", "-O2", "-o", tmp + "/" + src, src + ".cpp"])
r = subprocess.run([tmp + "/verify_antichain", "--selftest"], capture_output=True, text=True); print(r.stdout.strip()); fail |= r.returncode
numeric = [c for c in cases if c[2] != "not integers"]          # the Python verifier stops with an exception on non-integers
progs = {"verify_antichain.py": ([sys.executable, "verify_antichain.py"], numeric, ["43", "-q"]),
         "verify_antichain.cpp": ([tmp + "/verify_antichain"], cases, ["43", "-q"]),
         "verify_crt.cpp": ([tmp + "/verify_crt"], cases, ["43"])}
for name, (cmd, cs, opt) in progs.items():
    fn = tmp + "/cases.txt"; open(fn, "w").write("\n".join(c[0] for c in cs) + "\n")
    r = subprocess.run(cmd + [fn] + opt, capture_output=True, text=True)
    rejected = {int(m) for m in re.findall(r"^line (\d+):", r.stdout, re.M)}
    wrong = [(i, c[2]) for i, c in enumerate(cs, 1) if (i in rejected) == c[1]]
    good = sum(c[1] for c in cs); m = re.search(r"^(\d+) distinct valid sets", r.stdout, re.M)
    ok = not wrong and r.returncode == 1 and m and int(m.group(1)) == good and r.stdout.rstrip().endswith("FAILURE")
    fail |= not ok
    print("%-4s %-21s %d lines: %d valid accepted, %d invalid rejected%s" % ("ok" if ok else "FAIL", name, len(cs), good, len(cs) - good, "" if ok else "; wrong: %s" % wrong[:5]))
kinds = {}
for c in cases: kinds[c[2]] = kinds.get(c[2], 0) + 1
print("kinds:", ", ".join("%s: %d" % k for k in kinds.items()))
subprocess.call(["rm", "-rf", tmp])
print("VERIFIER GATE FAILED" if fail else "VERIFIER GATE PASSED"); sys.exit(1 if fail else 0)
