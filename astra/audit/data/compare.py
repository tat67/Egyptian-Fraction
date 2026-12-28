from pathlib import Path
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import isqrt
import re

@lru_cache(None)
def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

@lru_cache(None)
def is_squarefree_semiprime(n):
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            q = n // d
            return d != q and is_prime(d) and is_prime(q)
    return False

def validate(rows, label):
    for i, row in enumerate(rows, 1):
        assert len(row) in (47, 48), (label, i, len(row))
        assert len(row) == len(set(row)), (label, i, 'repeated denominator')
        assert all(is_squarefree_semiprime(n) for n in row), (label, i, 'non-semiprime')
        assert sum((Fraction(1,n) for n in row), Fraction(0)) == 1, (label, i, 'non-unit reciprocal sum')
    normalized = [tuple(sorted(row)) for row in rows]
    assert len(normalized) == len(set(normalized)), (label, 'duplicate solution')
    return set(normalized)

def read_old(path, k):
    rows = []
    for line in Path(path).read_text().splitlines():
        m = re.fullmatch(r'#\s*(\d+):\s*([0-9 ]+)', line)
        if m:
            assert int(m[1]) == len(rows) + 1
            row = tuple(map(int, m[2].split()))
            assert len(row) == k
            rows.append(row)
    assert len(rows) == {47:23,48:620}[k]
    return rows

old = validate(read_old('old47.txt', 47) + read_old('old48.txt', 48), 'arXiv v2')
new_rows = [tuple(map(int,line.split())) for line in Path('astra_subsets.txt').read_text().splitlines() if line.strip()]
new = validate(new_rows, 'Astra rerun')

print('Raw rows and distinct rows:', len(old), len(new_rows), len(new))
for k in (47,48):
    a = {x for x in old if len(x)==k}
    b = {x for x in new if len(x)==k}
    print(k, 'old:',len(a),'new:',len(b),'intersection:',len(a&b),'old only:',len(a-b),'new only:',len(b-a))
    for label, rows in [('old',a),('new',b)]:
        canonical = '\n'.join(' '.join(map(str,row)) for row in sorted(rows))+'\n'
        print(k, label, 'canonical SHA-256',sha256(canonical.encode()).hexdigest())
print('All rows have distinct squarefree semiprime denominators and exact reciprocal sum 1.')
for label, rows in [('old',old),('new',new)]:
    canonical = '\n'.join(' '.join(map(str,row)) for row in sorted(rows,key=lambda x:(len(x),x)))+'\n'
    print(label, 'canonical SHA-256',sha256(canonical.encode()).hexdigest())
print('old only total:',len(old-new),'new only total:',len(new-old))
if old!=new:
    print('Old only:', sorted(old-new)); print('New only:', sorted(new-old)); raise SystemExit(1)
print('EXACT SET EQUALITY VERIFIED')
