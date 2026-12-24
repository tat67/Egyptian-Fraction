from fractions import Fraction as F
from math import prod,isqrt
from itertools import combinations
import subprocess,sys
from pathlib import Path
from verify import check
S=[p for p in range(2,114) if all(p%j for j in range(2,isqrt(p)+1))]
Q=prod(S)
path,d,k,limit,width,trials,prog=sys.argv[1:]
d,k,limit,width,trials=map(int,(d,k,limit,width,trials))
fixed=set(map(int,Path(path).read_text().split()))
changes=[]
for line in sys.stdin:
    p,base,*v=map(int,line.split())
    if base:fixed.update(v)
    else:
        x=sum((F(1,n) for n in v),F())
        c=sum(1 if n>0 else -1 for n in v)-d*x
        if c<F(1,4):changes.append((c,x,list(map(abs,v))))
for a,b,c in combinations(S,3):
    n=a*b*c
    if n<d:fixed.add(n)
    if 3*abs(n-d)<n:changes.append((F(abs(n-d),n),F(1 if n>=d else -1,n),[n]))
for n in fixed:check(n)
r=Q-sum(F(Q,n)for n in fixed)
assert r.denominator==1
r=int(r)
budget=(limit-len(fixed))*10**9-d*r*10**9//Q
print('gap budget',budget,flush=True)
# Eliminate each prime once. All later changes have zero residue there.
P=[101,107,103,109,97,89,83,113,71,79,73,67,53,47,61,43,29,41,31,59,37]
if trials==5:
    P=[101,103,107,109,89,97,113,71,79,73,67,53,83,43,61,59,47,41,31,29,37]
assert sorted(P)==S[k:] and trials in (2,5)
data=[[r,Q,k,width,budget],[len(P),*P]]
for c,x,v in changes:
    key=next((p for p in P if x.denominator%p==0),1)
    data.append([key,int(x*Q),int(c*10**9),len(v),*v])
res=subprocess.check_output([prog],input=''.join(' '.join(map(str,v))+'\n' for v in data),text=True)
if res.strip():
    toggles=list(map(int,res.split()))
    assert len(toggles)==len(set(toggles))
    z=sorted(fixed.symmetric_difference(toggles))
    assert sum(F(1,n)for n in z)==1 and len(z)<=limit
    for n in z:check(n)
    Path(f'{path}.{len(z)}.{k}.{trials}.set').write_text('SET '+str(len(z))+' '+' '.join(map(str,z))+'\n')
    print('verified',len(z),flush=True)
