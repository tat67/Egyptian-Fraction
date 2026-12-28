"""Execute the same CLI workers in a new output directory. See README.md.
No archived ledger is used for "fresh". Only "smoke" selects sample jobs from
the archive. "resume" reads the ledgers of the given scratch directory.
"""
from pathlib import Path
import sys,subprocess,os,hashlib,importlib.util,json,shutil,math
root=Path(__file__).resolve().parents[1]
if not __debug__:raise RuntimeError('Do not run the verifier with optimized Python')
if len(sys.argv)<2 or sys.argv[1] not in ('fresh','resume','smoke'):
    raise SystemExit('python3 scripts/replay.py smoke | {fresh|resume} NEW_DIR [workers]')
mode=sys.argv[1]
workers=int(sys.argv[3]) if len(sys.argv)>3 else 4
assert 1<=workers<=32
def readmod(base,name,t):
    path=base/'scripts'/(name+'.py')
    spec=importlib.util.spec_from_file_location('cli_'+name,path)
    mod=importlib.util.module_from_spec(spec)
    old=sys.argv;sys.argv=[str(path),str(t),'status']
    try:spec.loader.exec_module(mod)
    finally:sys.argv=old
    return mod
def ask(proc,off,n):
    proc.stdin.write(f'{off} {n}\n')
    proc.stdin.flush()
    rows=[]
    while True:
        line=proc.stdout.readline()
        if not line:raise RuntimeError((off,n,proc.poll()))
        if line.startswith('DONE '):break
        rows.append(list(map(int,line.split())))
    j,w,c,ms=map(int,line.split()[1:])
    assert (j,w,c)==(off,n,len(rows)) and ms>=0
    return [j,w,ms,rows]
def close(proc):
    proc.stdin.close()
    assert proc.wait()==0
def smoke(name,t):
    m=readmod(root,name,t)
    info,done=m.read()
    proc=m.launch()
    try:
        assert m.init(proc)==info['total']
        print(name,'exe',m.sha(m.exe.read_bytes()),'total',info['total'],flush=True)
        for nonempty in [False,True]:
            off,w,_,rows=min([x for x in done.values() if bool(x[3])==nonempty], key=lambda x:(x[2],x[0]))
            data=ask(proc,off,w)
            assert rows==data[3]
            print('checked',name,off,w,len(rows),flush=True)
    finally:close(proc)
def suffix83(dest):
    m=readmod(dest,'runner',83)
    info,done=m.read()
    proc=m.launch()
    try:
        n=m.init(proc)
        assert n>=8
        if info is None:
            m.append(dict(source=m.sources(),width=8,threshold=83,depth=1,total=n,utc=m.utc()))
        else:assert n==info['total']
        for off in range(8,n,8):
            if off not in done:m.append(ask(proc,off,min(8,n-off)))
    finally:close(proc)
    m.verify(False)
if mode=='smoke':
    for name,t in [('runner',83),('prefix',83),('expanded',79)]:smoke(name,t)
    print('CLI samples passed.')
else:
    dest=Path(sys.argv[2]).resolve()
    assert not dest.is_relative_to(root) and not root.is_relative_to(dest)
    if mode=='fresh':
        dest.mkdir(parents=True,exist_ok=False)
        (dest/'logs').mkdir()
        for f in ['Audit','SemiprimeEgypt','data','lean-toolchain','lake-manifest.json',
                  'Expanded.lean','PrefixRunner.lean','Runner.lean','.lake']:
            (dest/f).symlink_to(root/f)
        (dest/'scripts').mkdir()
        for s in ['runner','expanded','prefix']:
            shutil.copy2(root/'scripts'/(s+'.py'),dest/'scripts')
        (dest/'replay-origin').write_text(str(root))
    assert (dest/'replay-origin').read_text()==str(root) and not (dest/'logs').is_symlink()
    for s in ['runner','expanded','prefix']:
        assert (root/'scripts'/(s+'.py')).read_bytes()==(dest/'scripts'/(s+'.py')).read_bytes()
    suffix83(dest)
    for name,t in [('prefix',83),('expanded',79)]:
        subprocess.run([sys.executable,'-u',str(dest/'scripts'/(name+'.py')),str(t),'run',str(workers)],check=True,cwd=dest)
    for label in ('prefix83','expanded79'):
        for kind in ('raw','normalized'):
            f=label+'-'+kind+'.txt'
            assert (dest/'logs'/f).read_bytes()==(root/'logs'/f).read_bytes()
            print('byte match',f)
    print('Fresh output files are in',dest/'logs')
