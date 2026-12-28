"""Run or audit a subdivision of the first 8 jobs, then merge the saved suffix of the compiled Lean executable. No C++ input is used.
Only final comparison opens the reference file. The progress ledger is append-only.
Usage: python3 scripts/prefix.py 83 run 8
       python3 scripts/prefix.py 83 verify
"""
from pathlib import Path
import sys,hashlib,json,time,os,datetime,subprocess,threading,queue,concurrent.futures,re
base=Path(__file__).resolve().parents[1]
log=base/'logs'
T=int(sys.argv[1]); assert T==83
mode=sys.argv[2] if len(sys.argv)>2 else "verify"
assert mode in ('run','verify','status')
width=8
name=f'prefix{T}'
ledger=log/(name+'.ndjson')
exe=base/'.lake/build/bin/prefixRunner'
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
sha=lambda b:hashlib.sha256(b).hexdigest()
def sources():
    done=set()
    def visit(p):
        if p in done or not (base/p).is_file():return
        done.add(p)
        for imp in re.findall(r'^import\s+(\S+)',(base/p).read_text(),flags=re.M):
            visit(imp.replace('.','/')+'.lean')
    visit('PrefixRunner.lean')
    done.update(['lean-toolchain','lake-manifest.json'])
    return {p:sha((base/p).read_bytes()) for p in sorted(done)}
def key(obj):
    return sha(json.dumps(obj,sort_keys=True,separators=(',',':')).encode())
def append(obj):
    line=json.dumps([obj,key(obj)],separators=(',',':'))+'\n'
    with ledger.open('ab',buffering=0) as f:
        assert f.write(line.encode())==len(line)
def read():
    info=None;done={}
    if ledger.exists():
        for line in ledger.read_bytes().splitlines():
            obj,dig=json.loads(line);assert key(obj)==dig
            if info is None:
                info=obj
                assert info['source']==sources() and info['width']==width and info['threshold']==T and info['policy']=='take8'
                continue
            i,n,ms,rows=obj
            assert 0<=i<info['total'] and i%width==0 and i not in done
            assert n==min(width,info['total']-i) and ms>=0
            assert all(0<len(row)<=48 and row==sorted(set(row)) for row in rows)
            done[i]=obj
    return info,done
def launch():
    return subprocess.Popen([str(exe),str(T)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
         cwd=base,text=True,bufsize=1,env=dict(os.environ,LEAN_NUM_THREADS='1'))
def init(proc):
    data=proc.stdout.readline().strip().split()
    assert len(data)==3 and data[:2]==['READY',str(T)],(data,proc.poll())
    return int(data[2])
def rss(proc):
    try:
        s=Path('/proc',str(proc.pid),'status').read_text()
        return int(re.search(r'VmRSS:\s+([0-9]+)',s).group(1))//1024
    except Exception:return 0
def run():
    started=time.monotonic()
    info,done=read()
    if info and sum(v[1] for v in done.values())==info['total']:return
    first=launch()
    total=init(first)
    assert total>0
    if info:
        assert info['total']==total
    else:
        info=dict(source=sources(),width=width,threshold=T,policy='take8',total=total,utc=utc())
        append(info)
    q=queue.Queue()
    for i in range(0,total,width):
        if i not in done:q.put((i,min(width,total-i)))
    limit=int(sys.argv[3]) if len(sys.argv)>3 else 6
    limit=min(limit,q.qsize(),max(1,5000//(rss(first)+70)))
    print(utc(),'threshold',T,'total',total,'remaining chunks',q.qsize(),'RSS MB',rss(first),'max workers',limit,'exe sha256',sha(exe.read_bytes()),flush=True)
    stop=threading.Event()
    lock=threading.Lock()
    last=0
    def drive(process=None):
        nonlocal last
        proc=process or launch()
        try:
            if not process:assert init(proc)==total
            while not stop.is_set():
                try:i,n=q.get_nowait()
                except queue.Empty:break
                proc.stdin.write(f'{i} {n}\n');proc.stdin.flush()
                rows=[]
                while True:
                    line=proc.stdout.readline()
                    if not line:raise RuntimeError((proc.poll(),i,n,utc()))
                    if line.startswith('DONE '):break
                    rows.append(list(map(int,line.split())))
                j,w,c,ms=map(int,line.split()[1:]);assert (j,w,c)==(i,n,len(rows))
                with lock:
                    rec=[i,n,ms,rows];append(rec);done[i]=rec
                    now=time.monotonic()
                    if now-last>=20 or len(done)<=5 or ms>30000:
                        print(utc(),round(now-started,1),'s',sum(v[1] for v in done.values()),'/',total,'raw',sum(len(v[3]) for v in done.values()),'recent',i,ms,'ms RSS MB',rss(proc),flush=True)
                        last=now
            proc.stdin.close()
            assert proc.wait()==0
        except BaseException:
            stop.set()
            proc.stdin.close()
            proc.wait()
            raise
    with concurrent.futures.ThreadPoolExecutor(limit) as pool:
        runs=[pool.submit(drive,first)]
        for _ in range(1,limit):runs.append(pool.submit(drive))
        for future in runs:future.result()
    print('completed',utc(),'wall_s',round(time.monotonic()-started,3),flush=True)
def verify(require_complete):
    info,done=read()
    if not info:
        print('no ledger'); assert not require_complete;return
    total=info['total']
    n=sum(row[1] for row in done.values())
    rows=[r for i in sorted(done) for r in done[i][3]]
    print('t',T,'processed',n,'total',total,'raw length',len(rows),'chunks',len(done),'distinct',len(set(map(tuple,rows))),flush=True)
    if n!=total:
        if require_complete:raise ValueError(('incomplete',n,total))
        return
    assert sorted(done)==list(range(0,total,width))
    assert n==total and len(set(map(tuple,rows)))==len(rows)
    suffix=log/'reuse83.ndjson'
    subprocess.run([sys.executable,base/'scripts'/'runner.py','83','status'],cwd=base,check=True)
    info,*rs=[json.loads(line)[0] for line in suffix.read_bytes().splitlines()]
    rs=sorted([x for x in rs if x[0]>=8])
    assert sorted(r[0] for r in rs)==list(range(8,info['total'],8))
    print('merge prefix',len(rows),'rows with original jobs 8 through',info['total']-1)
    rows += [r for i,w,ms,out in rs for r in out]
    assert len(set(map(tuple,rows)))==len(rows)
    print('merged raw length',len(rows),'all distinct')
    sorted_rows=sorted(rows,key=lambda r:(len(r),r))
    encode=lambda x:''.join(' '.join(map(str,r))+'\n' for r in x).encode()
    for keyname,data in [('raw',encode(rows)),('normalized',encode(sorted_rows))]:
        out=log/(name+'-'+keyname+'.txt')
        if out.exists():assert out.read_bytes()==data
        elif mode=='run':out.write_bytes(data)
        else:assert mode=='status'
        print(keyname,len(data),sha(data))
    ref=(base/'data/astra_subsets.txt').read_bytes()
    assert data==ref
    print('full byte comparison passed','length 47',sum(len(r)==47 for r in rows),'length 48',sum(len(r)==48 for r in rows),'ledger sha256',sha(ledger.read_bytes()))
if __name__=='__main__':
    if mode=='run':run()
    verify(mode!='status')
