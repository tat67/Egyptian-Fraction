#!/usr/bin/env python3
"""Real-scale positive control for padic_search ("planted solutions").

A random antichain M of K-J elements <= L (omega >= 2, sum of reciprocals in [1 - J/(L+1), 1); for J = 0 within 1/(L+1) of 1) and, for J = 1, a random
n > L (primes <= L/2, no element of M dividing n) are generated; the target is  sum_M 1/t (+ 1/n).  The engine is run with
that target (--plant) and must report the planted set; every reported set is re-verified here with exact fractions
(sum = target, antichain, sizes).  Since the planted M lies in the same value window as the real problem (target 1), the
search visits the same kind of tree, with every pruning rule active.

usage: [PLANT_SHIFT=1/100] plant_gate.py L K J NCASES SEED [engine options...]
"""
import os
import random
import subprocess
import sys
from fractions import Fraction


def omega(t):
    c, p = 0, 2
    while p * p <= t:
        if t % p == 0:
            c += 1
            while t % p == 0:
                t //= p
        p += 1
    return c + (1 if t > 1 else 0)


def is_antichain(S):
    S = sorted(S)
    return all(b % a for i, a in enumerate(S) for b in S[i + 1:])


def main():
    L, K, J, ncases, seed = (int(x) for x in sys.argv[1:6])
    extra = sys.argv[6:]
    rnd = random.Random(seed)
    E = [t for t in range(2, L + 1) if omega(t) >= 2]
    semis = [t for t in E if omega(t) == 2 and all(t % (p * p) for p in range(2, 40))]
    primes = [p for p in range(2, L // 2 + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
    km = K - J
    lo = 1 - Fraction(max(J, 1), L + 1)
    hi = Fraction(1) if J else 1 + Fraction(1, L + 1)
    shift = Fraction(os.environ.get("PLANT_SHIFT", "0"))   # optional: move the value window up (smaller slack, faster runs)
    lo += shift
    hi += shift
    fails = 0
    for case in range(ncases):
        while True:
            M = set(semis[:km])
            pool = [t for t in E if t <= 4 * semis[km - 1]]
            ok = False
            for step in range(4000):
                s = sum(Fraction(1, t) for t in M)
                if lo <= s < hi and step > 60:
                    ok = True
                    break
                r = rnd.choice(sorted(M))
                a = rnd.choice(pool)
                if a in M:
                    continue
                N = (M - {r}) | {a}
                if any(a % t == 0 or t % a == 0 for t in N if t != a):
                    continue
                s2 = s - Fraction(1, r) + Fraction(1, a)
                if s >= hi and s2 > s:
                    continue
                if s < lo and s2 < s:
                    continue
                if step <= 60 and s2 < lo:
                    continue
                M = N
            if not ok:
                continue
            if J == 0:
                plant = sorted(M)
                break
            n = 1
            for _ in range(200):
                n = 1
                for p in rnd.sample(primes, rnd.randint(2, 5)):
                    n *= p ** (1 if p > 23 else rnd.randint(1, 2))
                if n > L and n < 2 ** 120 and all(n % t for t in M):
                    break
            else:
                continue
            plant = sorted(M) + [n]
            break
        target = sum(Fraction(1, t) for t in plant)
        cmd = ["./padic_search", str(L), str(K), str(J), "--plant", " ".join(map(str, plant))] + extra
        print("plant %d: %s" % (case, " ".join(map(str, plant))), flush=True)
        res = subprocess.run(cmd, capture_output=True, text=True)
        sols = set()
        complete = False
        for line in res.stdout.splitlines():
            if line.startswith("SOL"):
                sols.add(tuple(int(x) for x in line.split()[1:]))
            if line.startswith("RESULT") and "complete=1" in line:
                complete = True
        bad = 0
        for sset in sols:
            if len(sset) != K or len(set(sset)) != K or not is_antichain(sset) or sum(Fraction(1, t) for t in sset) != target:
                bad += 1
            if sum(1 for t in sset if t > L) != J or any(omega(t) < 2 for t in sset):
                bad += 1
        found = tuple(plant) in sols
        status = "ok" if (found and bad == 0 and complete) else "FAIL"
        if status != "ok":
            fails += 1
        print("case %d: planted %s found=%s solutions=%d invalid=%d complete=%s  [%s]" % (case, "n=%d" % plant[-1] if J else "J=0", found, len(sols), bad, complete, status), flush=True)
        if status != "ok":
            print("  plant:", " ".join(map(str, plant)))
    print("DONE cases=%d failures=%d" % (ncases, fails))


if __name__ == "__main__":
    main()
