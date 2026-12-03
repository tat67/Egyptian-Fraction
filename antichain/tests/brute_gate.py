#!/usr/bin/env python3
"""Gate: padic_search must agree EXACTLY with plain brute force on small analogues.
Brute force: all (K-J)-antichains M of {t <= L : t has >= 2 distinct primes}; J=0: sum = a/b;
J=1: n = 1/(a/b - sum) integer > L and no element of M divides n.
usage: brute_gate.py NCASES SEED [--semi] [--big]
Every engine run is made with ROOTCHECK=1: with --rootlist the root list is compared with a plain enumeration of all n."""
import os, sys, random, subprocess, itertools
from fractions import Fraction
def omega(t):
    c, p = 0, 2
    while p * p <= t:
        if t % p == 0:
            c += 1
            while t % p == 0: t //= p
        p += 1
    return c + (t > 1)
def issemi(t):
    f, p, x = [], 2, t
    while p * p <= x:
        while x % p == 0: f.append(p); x //= p
        p += 1
    if x > 1: f.append(x)
    return len(f) == 2 and f[0] != f[1]
def brute(L, K, J, tgt, semi):
    U = [t for t in range(2, L + 1) if omega(t) >= 2 and (not semi or issemi(t))]
    out = set()
    def rec(i, M, s):
        if len(M) == K - J:
            if J == 0:
                if s == tgt: out.add(tuple(M))
            else:
                r = tgt - s
                if r > 0 and r.numerator == 1 and r.denominator > L and all(r.denominator % t for t in M):
                    out.add(tuple(M) + (r.denominator,))
            return
        for j in range(i, len(U)):
            t = U[j]
            if all(t % m and m % t for m in M):
                rec(j + 1, M + [t], s + Fraction(1, t))
    rec(0, [], Fraction(0))
    return out, U
def engine(L, K, J, tgt, semi, extra):
    cmd = ["./padic_search", str(L), str(K), str(J), "--target", str(tgt.numerator), str(tgt.denominator)] + (["--semi"] if semi else []) + extra
    res = subprocess.run(cmd, capture_output=True, text=True, env=dict(os.environ, ROOTCHECK="1"))
    out = set()
    for line in res.stdout.splitlines():
        if line.startswith("SOL"):
            out.add(tuple(int(x) for x in line.split()[1:]))
    if "complete=1" not in res.stdout or "ROOTCHECK FAILED" in res.stdout:
        print("ENGINE INCOMPLETE", cmd, res.stdout[-300:], res.stderr[-300:]); return None
    return out
def main():
    ncases, seed = int(sys.argv[1]), int(sys.argv[2]); semi = "--semi" in sys.argv; big = "--big" in sys.argv
    rnd = random.Random(seed); bad = 0; tot = 0
    for case in range(ncases):
        L = rnd.choice([30, 36, 40, 46, 52, 60] if not semi else [60, 80, 100, 120])
        J = rnd.choice([0, 1]); K = rnd.randint(3, 7) + J
        if big: L = rnd.choice([90, 100, 110, 120]); J = 1; K = rnd.randint(3, 4) + J      # more primes >= 29: exercises the root list (pair tables)
        U = [t for t in range(2, L + 1) if omega(t) >= 2 and (not semi or issemi(t))]
        # target: the sum of a random antichain (plus 1/n for J = 1), so that at least one solution exists
        for _ in range(1000):
            M = []
            cand = U[:]; rnd.shuffle(cand)
            for t in cand:
                if len(M) < K - J and all(t % m and m % t for m in M): M.append(t)
            if len(M) == K - J: break
        tgt = sum(Fraction(1, t) for t in M)
        if J == 1:
            # n: product of a few primes <= L/2, bigger than L, not divisible by an element of M
            ps = [p for p in range(2, L // 2 + 1) if omega(p) == 1 and all(p % d for d in range(2, p))]
            for _ in range(1000):
                n = 1
                for p in rnd.sample(ps, rnd.randint(1, 3)): n *= p ** rnd.choice([1, 1, 2])
                if n > L and all(n % t for t in M) and all(n % (p ** (max([0] + [e for e in range(1, 12) if any(u % p ** e == 0 for u in U)]) + 1)) for p in ps): break
            else: continue
            tgt += Fraction(1, n)
        if rnd.random() < 0.15: tgt = Fraction(1) if rnd.random() < 0.5 else Fraction(rnd.randint(1, 5), rnd.choice([2, 3, 4, 6, 12]))
        b, _ = brute(L, K, J, tgt, semi)
        lo = rnd.choice([3, 5, 7, 11]); hi = rnd.choice([7, 11, 13, 17, 19, 23, 29])
        for extra in ([], ["--noprune"], ["--forcesplit", str(rnd.choice([1, 2])), "--threads", "2"], ["--budgetnodes", str(rnd.choice([20, 200, 2000])), "--threads", "3"], ["--cmax", "1"], ["--cmax", "100000000"], ["--first", str(lo), str(hi)], ["--first", str(lo), str(hi), "--cmax", "3", "--budgetnodes", "50"], ["--noloss"],
                      ["--rootlist"], ["--rootlist", "--noprune"], ["--rootlist", "--noloss"], ["--rootlist", "--first", str(lo), str(hi)], ["--rootlist", "--budgetnodes", "50", "--threads", "3"]):
            if J == 0 and "--rootlist" in extra: continue
            e = engine(L, K, J, tgt, semi, extra); tot += 1
            if e is None: bad += 1; continue
            if e != b:
                bad += 1; print("MISMATCH L=%d K=%d J=%d target=%s extra=%s brute=%d engine=%d  missing=%s  spurious=%s" % (L, K, J, tgt, extra, len(b), len(e), sorted(b - e)[:3], sorted(e - b)[:3]))
        if case % 20 == 0: print("case", case, "L", L, "K", K, "J", J, "target", tgt, "solutions", len(b), flush=True)
    print("DONE runs=%d mismatches=%d" % (tot, bad))
main()
