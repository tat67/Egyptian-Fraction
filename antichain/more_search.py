#!/usr/bin/env python3
"""more_search.py -- constructive search for many 43-element antichain solutions (search only; every result is verified
afterwards by the exact verifiers, so nothing here has to be rigorous).

A solution is T = S u {n_1, ..., n_J}: a "small part" S (elements <= 1140, |S| = 43 - J) and J large elements.
With rho = 1 - sum_S 1/s = a/b (lowest terms) the large elements satisfy  sum 1/n_i = rho.

Method (NOTES section 11):
  * prefix elements n_1 .. n_{J-2}: n = d*q with d a divisor of the current denominator b whose prime set is independent in
    the graph of S (no s in S divides d), and q = ceil(b/(d*a)) + t.  Then  a/b - 1/n = (a*d*q - b)/(b*d*q)  has numerator
    d*(a*q - b/d): after cancelling d the numerator a*q - b/d is smaller than a*(t+1).  For the last prefix element only
    remainders with numerator <= EMAX are kept.
  * last two elements: e/M = 1/x + 1/y  <=>  (e*x - M)(e*y - M) = M^2, so x = (M + u)/e, y = (M + M^2/u)/e with u | M^2,
    u < M, u = -M (mod e).  The divisors u are enumerated by meet in the middle over the prime factorisation of M, joined
    on the residue mod e; primes dividing u (resp. M^2/u) divide x (resp. y), so both prime sets must be independent in the
    graph of S, which prunes most exponent vectors before the join.
  * every candidate is checked (all 43 elements distinct, > 1 ... no element divides another) before it is printed.

usage: python3 more_search.py PARTS_FILE PART_INDEX [options]   -> prints solutions (43 integers, ascending), one per line
"""
import sys, argparse, itertools
from math import isqrt
import gmpy2, os, ctypes
from gmpy2 import mpz
LIB = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'libmitm2.so'))
U64P = ctypes.POINTER(ctypes.c_uint64)
LIB.solve2.restype = ctypes.c_int

SMALLP = [p for p in range(2, 20000) if all(p % q for q in range(2, isqrt(p) + 1))]

def factor(n, rho_iters=20000):
    """factorisation dict of n (n < 10^40 or so); None if Pollard rho gives up (the candidate is then skipped)."""
    n = mpz(n); f = {}
    for p in SMALLP:
        if p * p > n: break
        if n % p == 0:
            k = 0
            while n % p == 0: n //= p; k += 1
            f[p] = k
    if n == 1: return f
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1: continue
        if gmpy2.is_prime(m, 30): f[int(m)] = f.get(int(m), 0) + 1; continue
        r = gmpy2.isqrt(m)
        if r * r == m: stack += [r, r]; continue
        d = brent(m, rho_iters)
        if d is None: return None
        stack += [d, m // d]
    return f

def brent(n, iters):
    for c in range(1, 6):
        y, r, q, g, x, ys = mpz(2), 1, mpz(1), mpz(1), mpz(2), mpz(2)
        m = 64; it = 0
        while g == 1 and it < iters:
            x = y
            for _ in range(r): y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)): y = (y * y + c) % n; q = q * abs(x - y) % n
                g = gmpy2.gcd(q, n); k += m
            r *= 2; it += r
        if g == n:
            g = mpz(1)
            while g == 1: ys = (ys * ys + c) % n; g = gmpy2.gcd(abs(x - ys), n)
        if 1 < g < n: return g
    return None

class Part:
    def __init__(self, S, emax, cap, tmax, maxq, use_c=True):
        self.S = sorted(S); self.J = 43 - len(S)
        b = mpz(1)
        for s in S: b = gmpy2.lcm(b, s)
        a = b - sum(b // s for s in S)
        g = gmpy2.gcd(a, b); self.a, self.b = a // g, b // g
        self.fb = factor(self.b); assert self.fb is not None
        self.emax, self.cap, self.tmax, self.maxq, self.use_c = emax, cap, tmax, maxq, use_c
        self.Sset = set(self.S)
        # forbidden prime pairs (semiprimes p*q in S) and the other elements of S (checked by division)
        self.adj = {}
        self.other = []
        for s in self.S:
            f = factor(s)
            if len(f) == 2 and all(v == 1 for v in f.values()):
                p, q = f
                self.adj.setdefault(p, set()).add(q); self.adj.setdefault(q, set()).add(p)
            else: self.other.append(s)
        self.out = []; self.seen = set()
        self.stats = dict(prefix=0, hits=0, cand=0, sols=0, capped=0)

    def indep(self, primes):
        for p in primes:
            a = self.adj.get(p)
            if a and any(q in primes for q in a): return False
        return True

    def ok_factored(self, f):   # no element of S divides the integer with factorisation f
        ps = set(f)
        if not self.indep(ps): return False
        return True

    def divisors_indep(self, fb):
        """divisors d of the number with factorisation fb whose prime set is independent (pairs only)."""
        ps = sorted(fb)
        res = []
        def rec(i, d, chosen):
            if i == len(ps): res.append((d, dict(chosen))); return
            p = ps[i]; rec(i + 1, d, chosen)
            a = self.adj.get(p, ())
            if any(q in chosen for q in a): return
            pk = 1
            for k in range(1, fb[p] + 1):
                pk *= p; chosen[p] = k; rec(i + 1, d * pk, chosen)
            del chosen[p]
        rec(0, mpz(1), {})
        return res

    def run(self, d1_slice=(0, 1)):
        self.prefix_level(self.a, self.b, self.fb, [], 0, d1_slice)
        return self.out

    def prefix_level(self, a, b, fb, chosen, depth, d1_slice=(0, 1)):
        left = self.J - len(chosen)
        if left == 2:
            self.solve2(a, b, fb, chosen); return
        last = (left == 3)
        divs = self.divisors_indep(fb) if not (last and self.scan_only) else []
        if last and self.scan:              # scan mode: consecutive integers n = q0 + t (no structure, factored one by one)
            q0 = b // a + 1
            for t in range(self.scan):
                n = q0 + t
                if n <= 1140 or n in chosen: continue
                fq = factor(n)
                if fq is None: continue
                if not self.ok_factored(fq) or any(n % s == 0 for s in self.other): continue
                if any(n % m == 0 or m % n == 0 for m in chosen): continue
                num = a * n - b; den = b * n; g = gmpy2.gcd(num, den); na, nb = num // g, den // g
                fnb = dict(fb)
                for p, k in fq.items(): fnb[p] = fnb.get(p, 0) + k
                for p in list(fnb):
                    v, m = 0, nb
                    while m % p == 0: m //= p; v += 1
                    if v: fnb[p] = v
                    else: del fnb[p]
                self.stats['prefix'] += 1
                self.solve2(na, nb, fnb, chosen + [n])
        if depth == 0:
            divs = [x for i, x in enumerate(divs) if i % d1_slice[1] == d1_slice[0]]
        for d, fd in divs:
            bd = b // d
            q0 = bd // a + 1               # a*q0 > b/d  <=>  1/(d*q0) < a/b
            for t in range(self.tmax if not last else self.tlast):
                q = q0 + t
                num = a * q - bd               # remainder numerator after cancelling d (before further gcd)
                den = b * q; g = gmpy2.gcd(num, den)
                if last and num // g > self.emax: continue          # (coincidental cancellations are frequent)
                if not last and self.emid and num // g > self.emid: continue
                n = d * q
                if n <= 1140 or n in chosen: continue
                if q > self.maxq: break
                fq = factor(q)
                if fq is None: continue
                fn = dict(fd)
                for p, k in fq.items(): fn[p] = fn.get(p, 0) + k
                if not self.ok_factored(fn): continue
                if any(n % s == 0 for s in self.other): continue
                if any(n % m == 0 or m % n == 0 for m in chosen): continue
                # remainder a/b - 1/n = num/(b*q), reduced by g
                na, nb = num // g, den // g
                fnb = dict(fb)
                for p, k in fq.items(): fnb[p] = fnb.get(p, 0) + k
                for p in list(fnb):          # exact valuations of the reduced denominator (it divides b*q)
                    v, m = 0, nb
                    while m % p == 0: m //= p; v += 1
                    if v: fnb[p] = v
                    else: del fnb[p]
                chk = mpz(1)
                for p, k in fnb.items(): chk *= mpz(p) ** k
                assert chk == nb, 'factorisation of the remainder denominator'
                self.stats['prefix'] += 1
                self.prefix_level(na, nb, fnb, chosen + [n], depth + 1)

    def solve2(self, e, M, fM, chosen):
        if self.use_c and len(fM) <= 63 and M < (mpz(1) << 255) and e * max(self.S) < (1 << 62):
            return self.solve2_c(e, M, fM, chosen)
        return self.solve2_py(e, M, fM, chosen)

    def solve2_c(self, e, M, fM, chosen):
        self.stats['hits'] += 1
        ps = sorted(fM); k = len(ps); pos = {p: i for i, p in enumerate(ps)}
        adj = [0] * k
        for i, p in enumerate(ps):
            for q in self.adj.get(p, ()):
                if q in pos: adj[i] |= 1 << pos[q]
        arr = lambda T, xs: (T * len(xs))(*xs)
        se = [int(s * e) for s in self.S]
        M4 = [int((M >> (64 * i)) & 0xFFFFFFFFFFFFFFFF) for i in range(4)]
        out = (ctypes.c_int8 * (self.cap * k))(); st = (ctypes.c_longlong * 4)()
        n = LIB.solve2(k, arr(ctypes.c_uint64, ps), arr(ctypes.c_int, [fM[p] for p in ps]), arr(ctypes.c_uint64, adj),
                       ctypes.c_uint64(int(e)), ctypes.c_uint64(int(M % e)), arr(ctypes.c_uint64, M4), len(se),
                       arr(ctypes.c_uint64, se), arr(ctypes.c_uint64, [int(M % x) for x in se]), self.cap, out, st)
        self.stats['cand'] += st[2]
        if n >= self.cap: self.stats['capped'] += 1
        for r in range(n):
            u = v = mpz(1)
            for i, p in enumerate(ps):
                kk = out[r * k + i]; u *= mpz(p) ** kk; v *= mpz(p) ** (2 * fM[p] - kk)
            assert u * v == M * M and u < M and (M + u) % e == 0 and (M + v) % e == 0
            self.check((M + u) // e, (M + v) // e, chosen)

    def solve2_py(self, e, M, fM, chosen):
        """all x < y with 1/x + 1/y = e/M, x = (M+u)/e, y = (M+M^2/u)/e, u | M^2, u < M, u = -M mod e."""
        self.stats['hits'] += 1
        ps = sorted(fM, key=lambda p: -fM[p])
        h = len(ps) // 2
        target = (-M) % e
        halves = []
        for part in (ps[:h], ps[h:]):
            lst = []          # (u_part, residue, set of primes in u, set of primes in v)
            def rec(i, u, su, sv):
                if i == len(part):
                    lst.append((u, int(u % e) if e > 1 else 0, frozenset(su), frozenset(sv))); return
                p = part[i]; E2 = 2 * fM[p]
                for k in range(E2 + 1):
                    inu, inv = k > 0, k < E2
                    if inu and any(q in su for q in self.adj.get(p, ())): continue
                    if inv and any(q in sv for q in self.adj.get(p, ())): continue
                    if inu: su.add(p)
                    if inv: sv.add(p)
                    rec(i + 1, u * mpz(p) ** k, su, sv)
                    su.discard(p); sv.discard(p)
            rec(0, mpz(1), set(), set())
            halves.append(lst)
        L, R = halves
        byres = {}
        for item in R: byres.setdefault(item[1], []).append(item)
        found = 0
        for u1, r1, su1, sv1 in L:
            if e > 1:
                need = int(target * gmpy2.invert(r1, e) % e)
            else: need = 0
            for u2, r2, su2, sv2 in byres.get(need, ()):
                u = u1 * u2
                if u >= M: continue
                if not self.indep(su1 | su2) or not self.indep(sv1 | sv2): continue
                self.stats['cand'] += 1
                assert (M * M) % u == 0 and (M + u) % e == 0 and (M + M * M // u) % e == 0
                x = (M + u) // e; y = (M + M * M // u) // e
                if self.check(x, y, chosen):
                    found += 1
                    if found >= self.cap: self.stats['capped'] += 1; return

    def check(self, x, y, chosen):
        if x <= 1140 or x == y: return False
        large = chosen + [x, y]
        if len(set(large)) != len(large): return False
        for n in (x, y):
            for s in self.S:
                if n % s == 0: return False
        for i in range(len(large)):
            for j in range(len(large)):
                if i != j and large[j] % large[i] == 0: return False
        t = tuple(sorted(self.S + [int(v) for v in large]))
        if t in self.seen: return False
        self.seen.add(t); self.stats['sols'] += 1
        sys.stdout.write(' '.join(map(str, t)) + '\n')
        return True

class Timeout(Exception): pass

def batch(A, parts):
    """worker A.worker of A.workers: run the parts with index = worker (mod workers) that are not yet in the done file;
    solutions go to OUT.w<worker>.txt, finished parts (index, #solutions, status, stats) to OUT.w<worker>.done."""
    import signal, time
    w, W = map(int, A.batch.split('/'))
    donef = '%s.w%d.done' % (A.out, w); solf = '%s.w%d.txt' % (A.out, w)
    done = set()
    if os.path.exists(donef):
        for l in open(donef): done.add(int(l.split()[0]))
    def alarm(sig, frm): raise Timeout()
    signal.signal(signal.SIGALRM, alarm)
    t_end = time.time() + A.budget
    with open(solf, 'a') as fo, open(donef, 'a') as fd:
        for idx in range(w, len(parts), W):
            if idx in done: continue
            if time.time() > t_end: break
            P = Part(parts[idx], A.emax, A.cap, A.tmax, A.maxq, not A.nocpp)
            P.emid = A.emid; P.scan = A.scan; P.scan_only = A.scan_only; P.tlast = A.tlast
            sys.stdout = fo
            status = 'ok'
            signal.alarm(A.partlimit)
            try: P.run((0, 1))
            except Timeout: status = 'timeout'
            finally:
                signal.alarm(0); sys.stdout = sys.__stdout__
            fo.flush()
            fd.write('%d %d %s %s\n' % (idx, P.stats['sols'], status, P.stats)); fd.flush()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('parts'); ap.add_argument('index', type=int, nargs='?', default=0)
    ap.add_argument('--batch', default='', help='w/W: batch mode, worker w of W (see batch())')
    ap.add_argument('--out', default='more', help='batch mode: output prefix')
    ap.add_argument('--budget', type=int, default=480, help='batch mode: stop starting new parts after this many seconds')
    ap.add_argument('--partlimit', type=int, default=30, help='batch mode: seconds per part')
    ap.add_argument('--emax', type=int, default=3000, help='largest remainder numerator before the two-term step')
    ap.add_argument('--cap', type=int, default=4000, help='at most this many solutions per prefix')
    ap.add_argument('--tmax', type=int, default=3, help='cofactor steps for prefix elements other than the last')
    ap.add_argument('--maxq', type=int, default=10**30, help='largest cofactor q')
    ap.add_argument('--tlast', type=int, default=1, help='cofactor steps for the last prefix element')
    ap.add_argument('--emid', type=int, default=0, help='largest numerator after a prefix element other than the last (0: any)')
    ap.add_argument('--scan', type=int, default=0, help='last prefix element: also scan this many consecutive integers')
    ap.add_argument('--scan-only', action='store_true', help='last prefix element: scan only')
    ap.add_argument('--nocpp', action='store_true', help='pure Python two-term step (for testing)')
    ap.add_argument('--slice', default='0/1', help='i/n: only divisors d_1 with index = i mod n at the first level')
    A = ap.parse_args()
    parts = [list(map(int, l.split())) for l in open(A.parts) if l.strip()]
    if A.batch: return batch(A, parts)
    P = Part(parts[A.index], A.emax, A.cap, A.tmax, A.maxq, not A.nocpp)
    P.emid = A.emid; P.scan = A.scan; P.scan_only = A.scan_only; P.tlast = A.tlast
    i, n = map(int, A.slice.split('/'))
    P.run((i, n))
    sys.stderr.write('part %d J=%d a=%d b=%d %s\n' % (A.index, P.J, P.a, P.b, P.stats))

if __name__ == '__main__':
    main()
