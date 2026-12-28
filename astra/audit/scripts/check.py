"""Check the package, regenerated literals, proof inventory and comparison."""
from pathlib import Path
import re,sys,hashlib,subprocess
base=Path(__file__).resolve().parents[1]
def sha(name):return hashlib.sha256((base/name).read_bytes()).hexdigest()
assert sha('cpp/solve_gpt.cpp')=='a96943460852f9139f1b35e4ca1fcabf9e3c77f68d4d8846ba1afcafd7f20da7'
assert sha('data/astra_subsets.txt')=='b8fd8eeaa9b7ba16c7404aebc05b24393cd0cbc879428ba49d0244ec4816d24b'
assert sha('SemiprimeEgypt/Basic.lean')=='9504d5d7309220697f8770b6796aa8f910b2ba7953880529d95a04d69925923d'
for prog in ('reconstruct','records','lower'):
    subprocess.run([sys.executable,base/'scripts'/(prog+'.py'),'--verify'],cwd=base,check=True)
r=subprocess.check_output([sys.executable,'compare.py'],cwd=base/'data')
assert r==(base/'logs/comparison_result.txt').read_bytes()
print(r.decode().splitlines()[-1])
for f in ('release83','release79','san83','san79','cxx2683'):
    assert ('exit 0 bytes 107238 sha256 '+sha('data/astra_subsets.txt')+' equal True') in (base/'logs'/(f+'.log')).read_text()
source=list((base/'Audit').glob('*.lean'))+[base/'Audit.lean',base/'SemiprimeEgypt/Basic.lean']
for path in source:
    s=path.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b',s),path
roots=[l.split()[-1] for l in (base/'Axioms.lean').read_text().splitlines() if l.startswith('#print axioms ')]
log=(base/'logs/axioms.log').read_text()
assert 'error' not in log
for name in roots:
    matches=re.findall("'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
    if not matches:assert "'"+name+"' does not depend on any axioms" in log,name
    for ax in matches:assert set(ax.split(', '))<={'propext','Classical.choice','Quot.sound'},(name,ax)
print(len(source),'Lean files scanned;',len(roots),'axiom reports checked.')
print('All package checks passed.')
