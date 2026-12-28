"""Exhaustive, exact row-by-row comparison of precomputation in both languages.
Only the two text dumps are temporary. No hashing is used to decide equality."""
from pathlib import Path
import collections, hashlib, itertools, os, subprocess, sys, tempfile
base=Path(__file__).resolve().parents[1]
digest=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(base/'cpp/solve_gpt.cpp')=='a96943460852f9139f1b35e4ca1fcabf9e3c77f68d4d8846ba1afcafd7f20da7'
skip={'P':0,'S':3,'I':1,'W':3,'F':4,'D':2,'H':1,'M':0,'OP':0,'OQ':0,'NP':0,'NQ':0,'CORE':0,'TAIL':0}
def compare(folder,t):
    paths=[folder/f'{x}{t}.dump' for x in ('cpp','lean')]
    rows=collections.Counter()
    cells=collections.Counter()
    lo={};hi={}
    sha=hashlib.sha256()
    with paths[0].open('rb') as c,paths[1].open('rb') as l:
        for i,(a,b) in enumerate(itertools.zip_longest(c,l,fillvalue=b''),1):
            if a!=b: raise ValueError((t,i,a[:260],b[:260]))
            sha.update(a)
            k,*data=a.split()
            k=k.decode('ascii')
            vals=list(map(int,data[skip[k]:]))
            rows[k]+=1;cells[k]+=len(vals)
            lo[k]=min(lo.get(k,10**50),min(vals))
            hi[k]=max(hi.get(k,-10**50),max(vals))
    assert set(rows)==set(skip)
    n=22 if t==83 else 21
    assert rows['CORE']==n*3 and rows['TAIL']==(95-n)*9 and rows['P']==78498
    assert rows['I']==95 and rows['D']==n*n and rows['S']==9*95*96//2
    assert rows['M']==3*n*(n-1)//2+9*sum(range(n,95))
    assert all(rows[k]==rows['M'] for k in ('OP','OQ','NP','NQ'))
    print('threshold',t,'C++/Lean full stream bytewise identical',paths[0].stat().st_size,'bytes')
    print('sha256',sha.hexdigest())
    print('type rows payload_integers min max')
    for k in skip: print(k,rows[k],cells[k],lo[k],hi[k])
    print('total rows',sum(rows.values()),'payload integers',sum(cells.values()),flush=True)
if __name__=='__main__':
    if len(sys.argv)>1:
        for t in map(int,sys.argv[2:]):compare(Path(sys.argv[1]),t)
    else:
        subprocess.run(['lake','build','probe'],cwd=base,check=True)
        with tempfile.TemporaryDirectory() as d:
            folder=Path(d)
            subprocess.run([os.getenv('CXX','g++'),'-std=c++20','-O3','-march=native','-D_GLIBCXX_ASSERTIONS',
                base/'cpp/read_tables.cpp','-o',folder/'reader'],check=True)
            for t in (83,79):
                for x,exe in (('cpp',folder/'reader'),('lean',base/'.lake/build/bin/probe')):
                    with (folder/f'{x}{t}.dump').open('xb') as f:
                        subprocess.run([exe,str(t)],stdout=f,check=True)
                compare(folder,t)
