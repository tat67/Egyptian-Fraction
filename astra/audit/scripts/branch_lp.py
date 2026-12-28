"""Explore a tree of conditional LP bounds. Every suggested bound must be rechecked."""
from relax import lp,primes,Path
import sys, json, time, collections, os
t,limit=int(sys.argv[1]),int(sys.argv[2])
dst=Path(sys.argv[3])
cache={tuple(d['h']):d for d in (map(json.loads,dst.read_text().splitlines()) if dst.exists() else [])}
start=time.monotonic()
counter=collections.Counter()
todo=[()]
while todo and len(cache)<limit:
    path=todo.pop(0)
    if path in cache:ans=cache[path]
    else:
        ans=lp(t,path,False,True)
        cache[path]=ans
        with dst.open('a') as f:print(json.dumps(ans,separators=(',',':')),file=f,flush=True)
    state='closed' if ans['val']>46.00000001 else 'branch' if ans['frac'] else 'open'
    counter[state]+=1
    if state=='branch':
        edge=ans['frac'][0][1] if path else 221
        todo.extend([path+(-edge,),path+(edge,)])
    print(len(cache),round(time.monotonic()-start,2),path,round(ans['val'],6),state,len(todo),dict(counter),flush=True)
print('queue',len(todo),'maxdepth',max(map(len,cache)),dict(counter),flush=True)
