"""Compile immutable original and compare *bytewise*, both accepted thresholds."""
import hashlib, pathlib, subprocess, os, sys, tempfile, concurrent.futures, re
base=pathlib.Path(__file__).resolve().parents[1]
src=base/'cpp/solve_gpt.cpp';logs=base/'logs'; rows=(base/'data/astra_subsets.txt').read_bytes()
digest=lambda b:hashlib.sha256(b).hexdigest()
assert digest(src.read_bytes())=='a96943460852f9139f1b35e4ca1fcabf9e3c77f68d4d8846ba1afcafd7f20da7'
def test(mode,exe,t):
    flags=[] if t==83 else [str(t)]
    env=dict(os.environ,ASAN_OPTIONS='detect_leaks=0:abort_on_error=1',UBSAN_OPTIONS='halt_on_error=1')
    r=subprocess.run([exe,*flags],stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env)
    msg=r.stderr.decode(errors='replace')+f'\nexit {r.returncode} bytes {len(r.stdout)} sha256 {digest(r.stdout)} equal {r.stdout==rows}\n'
    (logs/f'{mode}{t}.log').write_text(msg)
    print(mode,t,msg,flush=True)
    assert r.returncode==0 and r.stdout==rows
    assert re.search('Core nodes [0-9]+, tail nodes [0-9]+, direct nodes 1895, largest direct upper bound 472804, star calls [0-9]+',msg)
    assert '47 terms: 23\n48 terms: 620\nTotal: 643\n' in msg
    return msg
def main():
    cc=os.getenv("CXX","g++")
    mode=sys.argv[1] if len(sys.argv)>1 else 'release'
    flags={'release':['-std=c++20','-O3','-march=native'],
           'cxx26':['-std=c++26','-O3','-march=native'],
           'san':['-std=c++20','-O2','-g','-fno-omit-frame-pointer','-fno-pie','-no-pie','-fsanitize=address,undefined','-fno-sanitize-recover=all','-D_GLIBCXX_ASSERTIONS']}[mode]
    (logs/(mode+'-compile.log')).write_text(subprocess.check_output([cc,'--version'],text=True)+'\n'+' '.join([cc,*flags,'cpp/solve_gpt.cpp','-o','solve'])+'\n')
    with tempfile.TemporaryDirectory() as temp:
        out=pathlib.Path(temp)/'solve'
        subprocess.run([cc,*flags,src,'-o',out],check=True)
        with concurrent.futures.ThreadPoolExecutor(2) as ex:
            list(ex.map(lambda t:test(mode,out,t),[83] if mode=='cxx26' else [83,79]))
if __name__=='__main__':main()
