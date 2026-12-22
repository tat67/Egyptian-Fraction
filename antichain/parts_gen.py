#!/usr/bin/env python3
"""parts_gen.py -- enumerate "small parts" S for more_search.py (search only).

S = BASE u X: BASE = the 23 smallest squarefree semiprimes (common to all known parts), X = distinct squarefree semiprimes
from (82, 1140]; |S| = 43 - J and  0 < rho = 1 - sum_S 1/s <= EPS  (exact).  Small rho makes the numerator of rho small,
which is what makes a part productive.  Depth-first over X in increasing order; floating point is used only to prune
the search (every part printed is checked with exact integers), so a part near a boundary may be missed, never invented.

usage: python3 parts_gen.py J EPS [--maxfirst N] [--slice i/n]   -> one part per line (ascending integers)
"""
import sys, argparse, bisect
from math import gcd, isqrt

def semiprimes(lo, hi):
    out = []
    for n in range(lo, hi + 1):
        m, f, d = n, [], 2
        while d * d <= m:
            while m % d == 0: f.append(d); m //= d
            d += 1
        if m > 1: f.append(m)
        if len(f) == 2 and f[0] != f[1]: out.append(n)
    return out

BASE = semiprimes(2, 82)
assert len(BASE) == 23

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('J', type=int); ap.add_argument('eps', type=float)
    ap.add_argument('--slice', default='0/1', help='i/n: only branches whose first choice has index = i mod n')
    ap.add_argument('--cancel', default='2,3,5,7', help='primes that must not divide the denominator of rho')
    ap.add_argument('--maxedges', type=int, default=-1, help='at most this many pairs p, q of primes of D with p*q in S')
    ap.add_argument('--limit', type=int, default=0, help='stop after this many parts')
    A = ap.parse_args()
    J, eps = A.J, A.eps
    cancel = [int(x) for x in A.cancel.split(',') if x]
    maxedges = A.maxedges
    PR = [p for p in range(2, 600) if all(p % q for q in range(2, isqrt(p) + 1))]
    si, sn = map(int, A.slice.split('/'))
    pool = semiprimes(83, 1140)
    need = 43 - J - len(BASE)
    inv = [1.0 / x for x in pool]
    # exact arithmetic: common denominator of everything
    L = 1
    for x in BASE + pool: L = L * x // gcd(L, x)
    c = {x: L // x for x in BASE + pool}
    s0 = sum(1.0 / x for x in BASE); e0 = sum(c[x] for x in BASE)
    n = len(pool)
    # suffix bounds: largest possible sum of k reciprocals from positions >= i is sum inv[i:i+k]
    pre = [0.0]
    for v in inv: pre.append(pre[-1] + v)
    def maxsum(i, k): return pre[min(n, i + k)] - pre[i] if i + k <= n else -1.0
    minsum_tail = lambda k: pre[n] - pre[n - k]
    lo_t, hi_t = 1.0 - eps, 1.0
    count = 0; chosen = []
    out = sys.stdout.write
    def leaf(t_exact_sum, X):
        nonlocal count
        num = L - t_exact_sum
        if num <= 0: return
        g = gcd(num, L); D = L // g
        if num * 1 > eps * L * 1.0000001: return
        if any(D % p == 0 for p in cancel): return       # these primes must cancel out of the denominator of rho
        if maxedges >= 0:
            P = [p for p in PR if D % p == 0]
            Sx = set(BASE + X)
            if sum(1 for i, p in enumerate(P) for q in P[i + 1:] if p * q in Sx) > maxedges: return
        out(' '.join(map(str, sorted(BASE + X))) + '\n'); count += 1
        if A.limit and count >= A.limit: raise StopIteration
    def rec(i, k, s, e):
        if k == 1:
            # 1/t in [lo_t - s, hi_t - s)  ->  t in (1/(hi_t - s), 1/(lo_t - s)]
            a, b = hi_t - s, lo_t - s
            if a <= 0: return
            tmin = 1.0 / a
            tmax = 1.0 / b if b > 0 else float('inf')
            j0 = max(i, bisect.bisect_left(pool, int(tmin) - 1))
            j = j0
            while j < n and pool[j] <= tmax + 1:
                X = chosen + [pool[j]]; leaf(e + c[pool[j]], X); j += 1
            return
        for j in range(i, n - k + 1):
            if not chosen and j % sn != si: continue
            if s + maxsum(j, k) < lo_t: break           # even the largest remaining reciprocals are too small
            if s + inv[j] + minsum_tail(k - 1) >= hi_t: continue
            chosen.append(pool[j]); rec(j + 1, k - 1, s + inv[j], e + c[pool[j]]); chosen.pop()
    try: rec(0, need, s0, e0)
    except StopIteration: pass
    sys.stderr.write('J=%d eps=%g slice %s: %d parts\n' % (J, eps, A.slice, count))

if __name__ == '__main__':
    main()
