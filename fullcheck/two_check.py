"""Reject any completion for the two-edge shapes using increasing prime order."""
from fractions import Fraction as F
from itertools import combinations,product
from math import prod,isqrt
from functools import cache
from collections import Counter
import re
@cache
def factors(n):
    a=[]
    d=2
    while d*d<=n:
        while n%d==0:
            a.append(d)
            n//=d
        d+=1
    if n>1:a.append(n)
    return tuple(a)
def prime(n):return factors(n)==(n,)
S=[p for p in range(2,74) if prime(p)]
D=prod(S)
def sums(C):return sum(F(1,n) for n in C)
@cache
def centers(A):
    n=sum(prod(A)//q for q in A)
    return {p for p in factors(n) if p>73}
stats=Counter()
def rec(Z,d,b,last):
    stats['states']+=1
    if not d and not b:
        assert Z!=0, 'found a completion'
        return
    if Z<=0:return
    # All factors in the reduced denominator must be incident to a future edge.
    if prod(d)%Z.denominator:return
    if any(n==1 and Z.denominator%q for q,n in d.items()):return
    if b==0:
        for j in range(2,len(d)+1):
            for A in combinations(sorted(d),j):
                more={q:n-(q in A) for q,n in d.items() if n>(q in A)}
                if not more:
                    P=sums(A)/Z
                    assert P.denominator!=1 or P<=last or not prime(int(P))
                elif sum(more.values())>=2:
                    for p in centers(A):
                        if p>last:rec(Z-sums(A)/p,more,0,p)
        return
    hi=F(b,(last+1)**2)
    for q,n in d.items():
        if n>1:hi+=F(n,q*(last+1))
        else:
            a=Z.denominator//q*pow(Z.numerator,-1,q)%q
            hi+=F(1,q*(last+1+(a-last-1)%q))
    if hi<Z:return
    W=sum(F(n,q) for q,n in d.items())
    bound=int((W+F(b,last+1))/Z)
    if bound<=last:return
    stats['max_bound']=max(stats['max_bound'],bound)
    for p in range(last+2,bound+1,2):
        if not prime(p):continue
        free=[q for q,n in d.items() if n>1 or (Z.numerator*p-Z.denominator//q)%q==0]
        for j in range(max(0,2-b),len(free)+1):
            for A in combinations(free,j):
                v=Z-sums([q*p for q in A])
                more={q:n-(q in A) for q,n in d.items() if n>(q in A)}
                for r in range(max(0,2-j),b+1):
                    rec(v,more|({p:r} if r else {}),b-r,p)
raw=enumerate(open('archived48.txt'),1)
seen=set()
with open('two_checked.txt','w') as out:
 for line in open('d48'):
    i,b,*pairs=line.split()
    if b!='2':continue
    i=int(i)
    assert i not in seen
    seen.add(i)
    for idx,row in raw:
        if idx==i:break
    assert idx==i
    out.write(row)
    C=list(map(int,row.split(' C ')[1].split()))
    d=dict(tuple(map(int,t.split(':'))) for t in pairs)
    z=D-sum(D//n for n in C)
    rec(F(z,D),d,2,73)
assert len(seen)==73
print('two-edge shapes',len(seen),'completions 0',stats)
