from audit import *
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
def run(path,k,bb):
    count=0
    for l in open(path):
        head,tail=l.split(' C ')
        C=tuple(map(int,tail.split()))
        z=D-sum(D//n for n in C)
        U={q:-z*pow(D//q,-1,q)%q for q in S if z%q}
        if not U:continue
        for d,b,v in shapes(U,k-len(C)-len(U)):
            if b==bb and v>=F(z,D):
                count+=1
                rec(F(z,D),d,b,73)
    print(path,count,stats)
    stats.clear()
if __name__=='__main__':
    run('cores48_two_bb.txt',48,2)
    run('c47',47,1)
