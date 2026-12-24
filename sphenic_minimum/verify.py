"""Check explicit SET records and XOR differences against the first set."""
import sys
from math import lcm
from functools import cache

@cache
def check(n):
    d, k, a = 2, 0, n
    while d*d <= a:
        if a%d == 0:
            a //= d
            k += 1
            if a%d == 0:
                raise ValueError(n)
        d += 1
    if k+(a>1) != 3:
        raise ValueError(n)

def verify(name):
    seen = set()
    for i, row in enumerate(open(name)):
        tag, count, *data = row.split()
        terms = list(map(int, data))
        if terms != sorted(set(terms)):
            raise ValueError("duplicate or unsorted denominator")
        t = frozenset(terms)
        if tag == "XOR" and i:
            t ^= base
        elif tag != "SET":
            raise ValueError(tag)
        if i == 0:
            base = t
        if not t or len(t) != int(count) or t in seen:
            raise ValueError("bad size or duplicate set")
        for n in t:
            check(n)
        m = lcm(*t)
        if sum(m//n for n in t) != m:
            raise ValueError("sum differs from 1")
        seen.add(t)
    print(name, len(seen), 'verified, smallest', min(map(len,seen)))

if __name__ == '__main__':
    for name in sys.argv[1:] or ['best.txt', 'sphenic_examples.txt']:
        verify(name)
