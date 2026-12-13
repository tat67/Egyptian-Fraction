from collections import Counter
def cores(name):
    result=Counter()
    for row in open(name):
        header,edges=row.split(' C ')
        result[header,tuple(sorted(map(int,edges.split())))]+=1
    assert max(result.values())==1
    return result
for k in ['46','47']:
    left=cores('c'+k)
    right=cores('f'+k)
    assert left==right
    print(k,len(left),'identical cores and residues')
def sols(name):
    return {tuple(map(int,l.split(':')[1].split())) for l in open(name) if l.startswith('#')}
assert sols('solutions47.txt')==sols('o47')==sols('fo47')
print('All 47-term solution lists agree')
