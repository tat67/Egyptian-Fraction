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
P=S[k:];M=prod(S[:k]);m=(len(P)+1)//2
w=[0]*(1<<len(P))
for c,x,v in changes:
    mask=sum(1<<i for i,p in enumerate(P) if x.denominator%p==0)
    if mask:w[mask]+=10**30//(1000+int(c*3900))**8
for i in range(len(P)):
    z=1<<i
    for j in range(0,len(w),2*z):
        for u in range(j,j+z):w[u+z]+=w[u]
order=[]
for L in combinations(P,m):
    mask=sum(1<<P.index(p) for p in L)
    a=w[mask]*(len(P)-m);b=w[~mask]*m
    if m*2==len(P) and mask<len(w)//2:continue
    order.append((a+b-abs(a-b)//6,L))
for j,(_,L) in enumerate([(0,P[::2])]+sorted(order,reverse=True)[:trials]):
    R=[p for p in P if p not in L]
    B,C=prod(L),prod(R)
    l=r*pow(C,-1,B)%B;h=r*pow(B,-1,C)%C
    t=(r-l*C-h*B)//(B*C)
    data=[[budget,t],[len(L),l,*L],[len(R),h,*R]]
    for c,x,v in changes:
        if M%x.denominator==0:key=1;f=M
        elif M*B%x.denominator==0:key=max(p for p in L if x.denominator%p==0);f=M*B
        elif M*C%x.denominator==0:key=max(p for p in R if x.denominator%p==0);f=M*C
        else:continue
        data.append([key,int(x*f),int(c*10**9),len(v),*v])
    res=subprocess.check_output([prog,str(width)],input=''.join(' '.join(map(str,v))+'\n'for v in data),text=True)
    if res.strip():
        toggles=list(map(int,res.split()))
        assert len(toggles)==len(set(toggles))
        z=sorted(fixed.symmetric_difference(toggles))
        assert sum(F(1,n)for n in z)==1 and len(z)<=limit
        for n in z:check(n)
        Path(f'{path}.{len(z)}.{k}.{j}.set').write_text('SET '+str(len(z))+' '+' '.join(map(str,z))+'\n')
        print('verified',len(z),j,flush=True)
