"""Untrusted exploratory relaxation. Never used as an axiom or evidence of completeness."""
import sys, math, time, itertools, os
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from pathlib import Path
def primes(t):
    return [p for p in range(2,t) if all(p%d for d in range(2,math.isqrt(p)+1))]
def lp(t,history=(),report=True,keep=False):
    P=primes(t)
    E=list(itertools.combinations(P,2))
    W=[p*q for p,q in E]
    obj=[];bounds=[];I=[];J=[];V=[];B=[];dual={}
    def add(c=0,lo=None,hi=None):
        obj.append(c);bounds.append((lo,hi));return len(obj)-1
    def rule(terms,lim=0):
        for j,v in terms:I.append(len(B));J.append(j);V.append(v)
        B.append(lim)
    alpha=add(-1,0,2*t)
    beta={abs(d):add(-int(d>0)) for d in history}
    w={e:add(0,-200,200) for e in E}
    for p in P:
        M=add(1,0)
        z=[add() for _ in range(p)]
        rule([(z[0],-1)])
        for r in range(1,p):rule([(alpha,1/(p*t)),(z[r],-1)],1)
        for q in P:
            if p==q:continue
            y=[add() for _ in range(p)]
            for r in range(p):
                rule([(z[r],1),(y[r],-1)])
                u=[(z[(r-pow(q,-1,p))%p],1),(y[r],-1)]
                if p<q:rule(u+[(w[p,q],1)])
                else:
                    dual.setdefault(p*q,[]).append(len(B))
                    rule(u+[(w[q,p],-1),(alpha,1/(p*q))]+([(beta[p*q],1)] if p*q in beta else []),1)
            z=y
        rule([(z[0],1),(M,-1)])
    a=linprog(obj,sp.coo_matrix((V,(I,J)),shape=(len(B),len(obj))).tocsr(),B,bounds=bounds,method='highs-ipm',options={'threads':1})
    assert a.success,a.message
    marginal={d: -a.ineqlin.marginals[ii].sum() for d,ii in dual.items()}
    fracs=sorted((round(abs(0.5-x),4),d,round(x,4)) for d,x in marginal.items() if 0.001<x<0.999)
    if report:print(t,len(P),history,'bound',-a.fun,'alpha',a.x[alpha],'fracs',len(fracs),fracs[:9],flush=True)
    if keep:return dict(h=list(history),val=-a.fun,alpha=float(a.x[alpha]),left=[float(a.x[w[e]]) for e in E],bonus={d:float(a.x[j]) for d,j in beta.items()},frac=fracs)
    return -a.fun,fracs
if __name__=='__main__':
    for item in sys.argv[1:]:
        t0=time.monotonic()
        args=list(map(int,item.split(',')))
        lp(args[0],args[1:]);print('wall',time.monotonic()-t0,flush=True)
