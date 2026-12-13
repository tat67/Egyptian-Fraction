"""Alternate completion on shapes from shapes.cpp. Python >=3.10 and sympy."""
from itertools import combinations
from math import prod,isqrt
from functools import cache
from collections import Counter
from sympy import factorint
import sys
K=int(sys.argv[1])
S=[p for p in range(2,74) if all(p%q for q in range(2,isqrt(p)+1))]
D=prod(S)
unit={p:D//p for p in S}
price={p*q:D//(p*q) for p,q in combinations(S,2)}
@cache
def prime(p):
    return p>1 and all(p%i for i in range(2,isqrt(p)+1))
@cache
def stars(A):
    t=prod(A)
    n=sum(t//q for q in A)
    fs=factorint(n)
    assert n==prod(p**e for p,e in fs.items()) and n<2**64
    # Deterministic primality in this range. The final solutions also undergo trial division in verify.py.
    return [(int(p),A,(n//p)*(D//t)) for p in fs if p>73]
@cache
def catalogue(W):
    return [c for j in range(2,len(W)+1) for A in combinations(W,j) for c in stars(A)]
def emit(G):
    t=tuple(sorted(C+G))
    assert len(t)==len(set(t))<=K and sum(D//n for n in C)==D-z
    assert t not in found
    found.add(t)
    counts['solutions',b,len(t)]+=1
def pair(d,v,G,used):
    if v<=0 or not d or max(d.values())>2:return
    w=sum(unit[q]*n for q,n in d.items())
    limit=(w+D//79)//v
    counts['max bound']=max(counts['max bound'],limit)
    forced=tuple(q for q in d if d[q]==2)
    ones=[q for q in d if d[q]==1]
    if limit>1000000:print('large bound',limit,d,file=sys.stderr,flush=True)
    for p in range(79,limit+1,2):
        if p in used or not prime(p):continue
        if v*p*p>w*p+D:break
        free=[q for q in ones if (v*p-unit[q])%q==0]
        for j in range(0 if forced else 1,len(free)+1):
            for extra in combinations(free,j):
                A=forced+extra
                B=forced+tuple(q for q in ones if q not in extra)
                if not B:continue
                a=sum(unit[q] for q in A)
                denom=v*p-a
                if denom<=0:continue
                Q,rem=divmod((w-a)*p+D,denom)
                if rem or Q<=p or Q in used or not prime(Q):continue
                emit(G+[p*Q]+[q*p for q in A]+[q*Q for q in B])
def choose(d,v,G,used,pos):
    if b==1:pair(d,v,G,used)
    elif not d and v==0:emit(G)
    if v<=0:return
    for i in range(pos,len(candidates)):
        p,A,val=candidates[i]
        if p in used or not all(q in d for q in A):continue
        rest={q:n-(q in A) for q,n in d.items() if n>(q in A)}
        choose(rest,v-val,G+[q*p for q in A],used|{p},i+1)
found=set();counts=Counter()
cores=enumerate(open(sys.argv[2]),1)
idx=0
two=open('two%d.txt'%K,'w')
for line in open('d%d'%K):
    row=line.split()
    i,b=map(int,row[:2])
    if i!=idx:
        for idx,raw in cores:
            if i==idx:break
        assert i==idx
        C=list(map(int,raw.split(' C ')[1].split()))
        z=D-sum(price[n] for n in C)
    counts['shapes',b]+=1
    if b==-1:
        assert z==0
        emit([]);continue
    if b==2:
        two.write(raw);continue
    assert b in (0,1)
    d=dict(tuple(map(int,t.split(':'))) for t in row[2:])
    candidates=[(p,A,v) for p,A,v in catalogue(tuple(d)) if all(d[q]>1 or (z*p-unit[q])%q==0 for q in A)]
    counts['candidates',b]+=len(candidates)
    if candidates or b:choose(d,z,[],set(),0)
two.close()
print(counts)
with open('alternate%d.txt'%K,'w') as f:
    for t in sorted(found,key=lambda a:(len(a),a)):print(*t,file=f)
