"""Offline checks of archived data, plus optional live Lean build and axiom audit.
Usage: python3 scripts/verify_all.py [--build]
"""
from pathlib import Path
import sys,subprocess,hashlib,re,json
base=Path(__file__).resolve().parents[1]
if not __debug__:raise SystemExit('Python optimization must be disabled.')
assert sys.argv[1:] in ([],['--build'])
def run(*args):
    return subprocess.run(args,cwd=base,check=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_roots(log):
    names=re.findall(r'^#print axioms (\S+)',(base/'Axioms.lean').read_text(),re.M)
    assert len(set(names))==len(names)
    assert all(item not in log for item in ['sorryAx','error:','Lean.ofReduceBool','Lean.trustCompiler'])
    for n in names:
        a=re.findall("'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
        assert len(a)==1 or "'"+n+"' does not depend on any axioms" in log,n
        for row in a:assert set(re.split(r',\s*',row)) <= {'propext','Classical.choice','Quot.sound'}
    return len(names)
if (base/'SHA256SUMS').exists():
    for line in (base/'SHA256SUMS').read_text().splitlines():
        d,n=line.split('  ',1); assert sha(base/n)==d,n
    print('All archive hashes checked.',flush=True)
for name in ['check.py','observed.py 79 --verify','merged.py --verify',
             'raw_proof.py 79 --verify','raw_proof.py 83 --verify']:
    run(sys.executable,'scripts/'+name.split()[0],*name.split()[1:])
h=(base/'logs'/'both.sha256').read_text()
for line in h.splitlines():
    d,n=line.split('  ',1);assert sha(base/n)==d,n
def points(n):return [json.loads(x)[0] for x in (base/'logs'/n).read_bytes().splitlines()]
_,*suffix=points('reuse83.ndjson')
_,*prefix=points('prefix83.ndjson')
_,*full=points('expanded79.ndjson')
assert len(suffix)==3734 and min(x[0] for x in suffix)==8
assert len(prefix)==14061 and len(full)==13783
for rows,cap in [(prefix,112485),(suffix,29880-8),(full,110262)]:
    assert sum(x[1] for x in rows)==cap
def flatten(updates):return [r for x in sorted(updates) for r in x[3]]
first=flatten(prefix)+flatten(suffix);second=flatten(full)
assert len(first)==len(second)==643 and sorted(first)==sorted(second)
assert [sum(len(r)==n for r in first) for n in (47,48)]==[23,620]
for xs,tag in [(first,'prefix83'),(second,'expanded79')]:
    data=''.join(' '.join(map(str,r))+'\n' for r in xs).encode()
    assert data==(base/'logs'/(tag+'-raw.txt')).read_bytes()
for binary,log in [('runner','reuse83-run.log'),('prefixRunner','prefix83-run.log'),('expanded','expanded79-run.log')]:
    digest=re.search(r'exe sha256 ([a-f0-9]{64})',(base/'logs'/log).read_text())[1]
    assert digest+'  .lake/build/bin/'+binary+'\n' in (base/'logs'/'cli-rebuild.sha256').read_text()
print('Both raw orders'+', all '+str(len(prefix)+len(suffix)+len(full))+' interval records and both count distributions checked.')
project=list((base/'Audit').glob('*.lean'))+list(base.glob('*.lean'))+list((base/'SemiprimeEgypt').glob('*.lean'))
for f in project:
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|sorryAx)\b',f.read_text()),f
print(len(project),'project Lean sources scanned.')
count=check_roots((base/'logs'/'axioms.log').read_text())
print(count,'archived axiom reports checked.',flush=True)
if '--build' in sys.argv:
    run('lake','build')
    run('lake','build','runner','prefixRunner','expanded','enumerate','probe')
    fresh=subprocess.check_output(['lake','env','lean','Axioms.lean'],cwd=base,text=True)
    assert check_roots(fresh)==count
    print(count,'new axiom reports checked.')
print('OK. The closed evaluation of the entire search is not certified by this script.')
