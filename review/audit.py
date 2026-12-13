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
def check(C,k):
    assert len(set(C))==len(C)==k and sums(C)==1
    P=set()
    for n in C:
        p,q=factors(n)
        assert p<q
        P.update((p,q))
    for p in P:assert sum(pow(n//p,-1,p) for n in C if n%p==0)%p==0
    return sorted(P-{*S})
def listed(k):
    return [tuple(map(int,line.split(':')[1].split())) for line in open(f'solutions{k}.txt') if line.startswith('#')]
for k in (47,48):
    L=listed(k)
    assert len(set(L))==len(L)==(23 if k==47 else 620)
    big=[check(C,k) for C in L]
    print(k,Counter((len(P),prod(P) in C if len(P)==2 else False) for P,C in zip(big,L)),max(map(max,L)),sorted(set.intersection(*map(set,L))))
    print(sorted({p for P in big for p in P})[-6:])
pdf=open('paper.txt').read().split('A    The 23 representations')[-1]
for i,C in enumerate(listed(47),1):
    m=re.search(r'(?m)^\s*'+str(i)+r'\.\s+((?:\d+,\s*){46}\d+)',pdf)
    assert m and tuple(map(int,m[1].split(',')))==C,i
print('Appendix A matches')
for k in (35,37,38,46,47,48):
    A=[i for i in range(6,160) if len(set(factors(i)))==len(factors(i))==2][:k]
    print(k,A[-1],float(sums(A)))
B=[p for p in range(79,300) if prime(p)]
@cache
def single(q,r):
    p=79
    while not (prime(p) and (pow(p,-1,q)+r)%q==0):p+=1
    return F(1,p*q)
@cache
def multi(q,d):return sums([q*p for p in B[:d]])
@cache
def centers(A):
    n=sum(prod(A)//q for q in A)
    return {p for p in factors(n) if p>73}
def shapes(U,h):
    d={q:1 for q in U}
    def more(i,h,v):
        if (d.get(2,0)+U.get(2,0))%2==0:
            for b in range(h+1):yield d,b,v+F(b,79*83)
        if h==0:return
        for j in range(i,len(S)):
            q=S[j]
            a=int(q in U)
            if h+a<2:continue
            v0=v-single(q,U[q]) if a else v
            for n in range(2,h+a+1):
                d[q]=n
                yield from more(j+1,h+a-n,v0+multi(q,n))
            if a:d[q]=1
            else:del d[q]
    yield from more(0,h,sum(single(q,r) for q,r in U.items()))
def solve(k):
    ans=set()
    counts=Counter()
    for line in open('c'+str(k)):
        head,tail=line.split(' C ')
        C=tuple(sorted(map(int,tail.split())))
        assert all(n in small for n in C) and len(C)==len(set(C))
        z=D-sum(D//n for n in C)
        Z=F(z,D)
        U={q:-z*pow(D//q,-1,q)%q for q in S if z%q}
        assert U==dict(tuple(map(int,t.split(':'))) for t in head.split()[4:])
        if not U:
            assert Z==0
            ans.add(C)
            continue
        for d,b,v in shapes(U,k-len(C)-len(U)):
            counts['tried']+=1
            if v<Z:continue
            counts[b]+=1
            assert b<=1
            cand=[]
            for n in range(2,len(d)+1):
                for A in combinations(sorted(d),n):
                    for p in centers(A):
                        if all(d[q]>1 or (pow(p,-1,q)+U[q])%q==0 for q in A):
                            cand.append((p,A))
            counts['stars']+=len(cand)
            if not b:
                for size in range(1,len(cand)+1):
                    for cover in combinations(cand,size):
                        if len({p for p,A in cover})!=size:continue
                        if Counter(q for p,A in cover for q in A)!=d:continue
                        G=tuple(p*q for p,A in cover for q in A)
                        if sums(G)==Z:ans.add(tuple(sorted(C+G)))
                continue
            # No possible separate stars on the actual b=1 instances.
            assert not cand and Z>0
            if max(d.values())>2:continue
            W=sum(F(n,q) for q,n in d.items())
            bound=int((W+F(1,79))/Z)
            counts['maxP']=max(counts['maxP'],bound)
            for p in range(79,bound+1):
                if not prime(p):continue
                # p is smaller. Any singleton incompatible with p must attach to Q.
                forced={q for q in d if d[q]==2}
                free=[q for q in d if d[q]==1 and (pow(p,-1,q)+U[q])%q==0]
                for j in range(len(free)+1):
                    for J in combinations(free,j):
                        A=forced.union(J)
                        R=(set(d)-A)|forced
                        if not A or not R:continue
                        rem=Z-sums([p*q for q in A])
                        if rem<=0:continue
                        Q=(sums(R)+F(1,p))/rem
                        counts['Q tested']+=1
                        assert Q.denominator!=1 or Q<=p or not prime(int(Q))
    print(k,counts,len(ans))
    assert ans==(set(listed(47)) if k==47 else set())
small={p*q for p,q in combinations(S,2)}
if __name__=="__main__":
    for k in (46,47):solve(k)
