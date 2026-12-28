"""Rebuild standalone proposed integer bounds and factorizations.
HiGHS is used for suggestions only. The checker uses exact integers."""
import itertools,json,math,pathlib,sys
ROOT=pathlib.Path(__file__).resolve().parents[1]
P=[p for p in range(2,73) if all(p%d for d in range(2,math.isqrt(p)+1))]
E=list(itertools.combinations(P,2))
U=10**16
A=U//146+1
def score(x,y):return U//(x*y)+1-A
def solve(use):
    import numpy as np, scipy.sparse as sp
    from scipy.optimize import linprog
    obj=[];bounds=[];I=[];J=[];V=[];B=[]
    def add(c=0,lo=None,hi=None):
        obj.append(c);bounds.append((lo,hi));return len(obj)-1
    def rule(terms,lim=0):
        for j,v in terms:I.append(len(B));J.append(j);V.append(v)
        B.append(lim)
    alpha=add(-1,0,146);beta=add(-use)
    w={e:add(0,-100,100) for e in E}
    for p in P:
        M=add(1,0)
        z=[add() for _ in range(p)]
        rule([(z[0],-1)])
        for r in range(1,p):rule([(alpha,1/(p*73)),(z[r],-1)],1)
        for q in P:
            if p==q:continue
            y=[add() for _ in range(p)]
            for r in range(p):
                rule([(z[r],1),(y[r],-1)])
                t=[(z[(r-pow(q,-1,p))%p],1),(y[r],-1)]
                if p<q:rule(t+[(w[p,q],1)])
                else:rule(t+[(w[q,p],-1),(alpha,1/(p*q))]+([(beta,1)] if p*q==221 else []),1)
            z=y
        rule([(z[0],1),(M,-1)])
    ans=linprog(obj,sp.coo_matrix((V,(I,J)),shape=(len(B),len(obj))).tocsr(),B,bounds=bounds,method='highs-ipm')
    assert ans.success
    return dict(use=use,bonus=round(A*ans.x[beta]),left=[round(A*ans.x[w[e]]) for e in E])
def verify(d):
    w=dict(zip(E,d['left'],strict=True))
    for p,q in E:w[q,p]=score(p,q)+(d['bonus'] if p*q==221 else 0)-w[p,q]
    total=0;cnt=0
    for p in P:
        c=score(p,73);assert c<=0
        z=[0]+[c]*(p-1)
        for q in P:
            if p==q:continue
            z=[max(z[r],z[(r-pow(q,-1,p))%p]+w[p,q]) for r in range(p)]
            cnt+=p
        total+=z[0]
    gap=U+d['use']*d['bonus']-45*A-total
    print('use221',d['use'],'cells',cnt,'sum',total,'strict gap',gap,'ratio',(gap+45*A)/A,flush=True)
    assert gap>0
def cert():
    rows=[];fs={}
    for s in (ROOT/'data/astra_subsets.txt').read_text().splitlines():
        ds=list(map(int,s.split()));D=math.lcm(*ds)
        assert sum(D//d for d in ds)==D and ds==sorted(set(ds))
        for d in ds:
            if d not in fs:
                p=next(x for x in range(2,math.isqrt(d)+1) if d%x==0);q=d//p
                assert p<q and all(q%i for i in range(2,math.isqrt(q)+1))
                fs[d]=[p,q]
        rows.append([D,ds])
    assert len(set(tuple(d) for _,d in rows))==len(rows)==643
    result=dict(factors=fs,rows=rows)
    print(len(fs),'factors',len(rows),'rows',max(x for x,d in rows),'max lcm',flush=True)
    return json.dumps(result,separators=(',',':'))+'\n'
if __name__=='__main__':
    out=ROOT/'data/witnesses.json'
    if '--verify' in sys.argv: assert out.read_text()==cert()
    else:out.write_text(cert())
    path=ROOT/'data/lower46.json'
    if '--verify' in sys.argv:cases=json.loads(path.read_text())
    else:cases=[solve(i) for i in (0,1)]
    assert [d['use'] for d in cases]==[0,1]
    for d in cases:verify(d)
    if '--verify' not in sys.argv:path.write_text(json.dumps(cases)+'\n')
