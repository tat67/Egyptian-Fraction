from fractions import Fraction
import re,math,sys,hashlib,collections
from functools import cache
@cache
def factor(n):
    for p in range(2,math.isqrt(n)+1):
        if n%p==0:
            q=n//p
            assert q>p and all(q%i for i in range(2,math.isqrt(q)+1)),n
            return p,q
    raise ValueError(n)
def key(seq):return tuple(sorted(seq))
def readrows(path,pattern):
    out=[]
    for l in open(path):
        if re.match(pattern,l):
            out.append(key(map(int,l.split(':')[1].split())))
    assert len(out)==len(set(out)),path
    return set(out)
def check(k):
    log=open('run%d.log'%k).read()
    for name in ('unresolved cores','probable (not proven) primes used'):
        assert re.search(re.escape(name)+r'\s*:\s*0\n',log)
    assert 'The list is complete' in log and 'BAD' not in log
    result=readrows('run%d.log'%k,r'^(#|\(smaller\))')
    for m in range(47,k+1):
        expected=readrows('solutions%d.txt'%m,r'^#')
        got={t for t in result if len(t)==m}
        print('budget',k,'size',m,'computed',len(got),'archive',len(expected),'missing',len(expected-got),'extra',len(got-expected))
        assert got==expected and len(got)=={47:23,48:620}[m]
        counts=collections.Counter()
        for t in got:
            assert len(set(t))==m and sum(Fraction(1,n) for n in t)==1
            residues=collections.Counter()
            for n in t:
                p,q=factor(n)
                residues[p]+=pow(q,-1,p)
                residues[q]+=pow(p,-1,q)
            assert all(r%p==0 for p,r in residues.items())
            counts[len({p for p in residues if p>73}),sum(factor(n)[0]>73 for n in t)]+=1
        print('classes (large primes, large-large edges)',counts)
    assert all(47<=len(t)<=k for t in result)
    data=''.join(' '.join(map(str,t))+'\n' for t in sorted(result,key=lambda t:(len(t),t)))
    open('answers%d.txt'%k,'w').write(data)
    print('exact checks and congruences passed, SHA256',hashlib.sha256(data.encode()).hexdigest())
for k in map(int,sys.argv[1:]):check(k)
