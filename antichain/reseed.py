#!/usr/bin/env python3
"""reseed.py -- find siblings of known 43-element solutions (search only; every output is verified separately).

For a known set T = S u {n_1..n_J} (S = its elements <= 1140), keep J - 2 - depth of the large elements as a fixed
prefix P and re-solve the rest completely with more_search.Part.prefix_level:
  depth 0: the remaining two elements, i.e. every solution of rho - sum_P 1/p = 1/x + 1/y (two-term step, C++ MITM);
  depth 1: one structured element n = d*q (d an independent divisor of the denominator, q = q0..q0+tlast-1), then the
           two-term step;
  depth 2: a structured middle element (q = q0..q0+tmax-1, reduced numerator <= emid), then as depth 1.
Seeds (S, P) are deduplicated; worker w of W takes the seeds with index = w (mod W).  New sets go to stdout.

usage: python3 reseed.py SETS_FILE --depth 0|1|2 [--worker w/W] [--budget SEC] [--seedlimit SEC] [--emax E] [--tlast T]
                         [--tmax T] [--emid E] [--cap C] [--maxdigits D] [--stats FILE]
"""
import sys, argparse, signal, time, itertools
from gmpy2 import mpz
import gmpy2
import more_search as ms

class Timeout(Exception): pass

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('sets'); ap.add_argument('--depth', type=int, default=0)
    ap.add_argument('--worker', default='0/1'); ap.add_argument('--budget', type=int, default=500)
    ap.add_argument('--seedlimit', type=int, default=20, help='seconds per seed')
    ap.add_argument('--emax', type=int, default=100000, help='depth 1: numerator bound before the two-term step')
    ap.add_argument('--tlast', type=int, default=1); ap.add_argument('--cap', type=int, default=100000)
    ap.add_argument('--tmax', type=int, default=2, help='depth 2: cofactor steps for the middle element')
    ap.add_argument('--emid', type=int, default=10 ** 12, help='depth 2: numerator bound after the middle element')
    ap.add_argument('--maxdigits', type=int, default=45, help='skip prefixes with an element of more digits')
    ap.add_argument('--stats', default='', help='append per-worker summary to this file')
    A = ap.parse_args()
    w, W = map(int, A.worker.split('/'))
    seeds = {}                     # (S, P) -> None, insertion ordered
    for l in open(A.sets):
        t = list(map(int, l.split()))
        if not t: continue
        S = tuple(x for x in t if x <= 1140); L = [x for x in t if x > 1140]
        k = len(L) - 2 - A.depth
        if k < 0: continue
        for P in itertools.combinations(L, k):
            if any(len(str(p)) > A.maxdigits for p in P): continue
            seeds.setdefault((S, P), None)
    seeds = list(seeds)
    parts = {}; fcache = {}
    def alarm(sig, frm): raise Timeout()
    signal.signal(signal.SIGALRM, alarm)
    t_end = time.time() + A.budget
    st = dict(seeds=0, skipped=0, timeouts=0, sols=0)
    for i in range(w, len(seeds), W):
        if time.time() > t_end: break
        S, P = seeds[i]
        if S not in parts:
            Pt = ms.Part(list(S), A.emax, A.cap, A.tmax, 10 ** 60)
            Pt.emid = A.emid; Pt.scan = 0; Pt.scan_only = False; Pt.tlast = A.tlast
            parts[S] = Pt
        Pt = parts[S]
        signal.alarm(A.seedlimit)
        try:
            a, b = mpz(Pt.a), mpz(Pt.b); fb = dict(Pt.fb); ok = True
            for p in P:
                if p not in fcache: fcache[p] = ms.factor(mpz(p))
                fp = fcache[p]
                if fp is None: ok = False; break
                num = a * p - b; den = b * p
                g = gmpy2.gcd(num, den); a, b = num // g, den // g
                for q, k in fp.items(): fb[q] = fb.get(q, 0) + k
            if not ok or a <= 0: st['skipped'] += 1; continue
            for q in list(fb):
                v, m = 0, b
                while m % q == 0: m //= q; v += 1
                if v: fb[q] = v
                else: del fb[q]
            chk = mpz(1)
            for q, k in fb.items(): chk *= mpz(q) ** k
            assert chk == b
            if A.depth == 0 and not (len(fb) <= 63 and b < (mpz(1) << 255) and a * 1140 < (1 << 62)):
                st['skipped'] += 1; continue          # outside the C++ two-term solver's range
            before = Pt.stats['sols']
            Pt.prefix_level(a, b, fb, list(P), 1)
            st['sols'] += Pt.stats['sols'] - before
            st['seeds'] += 1
        except Timeout: st['timeouts'] += 1
        finally: signal.alarm(0)
        sys.stdout.flush()
    msg = 'worker %s depth %d: %d seeds total, %s\n' % (A.worker, A.depth, len(seeds), st)
    sys.stderr.write(msg)
    if A.stats: open(A.stats, 'a').write(msg)

if __name__ == '__main__':
    main()
