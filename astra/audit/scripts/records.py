"""Generate kernel-checkable Lean literals from the user-supplied denominator list.
All checks are re-established in Lean. No Python oracle is used in a theorem."""
from pathlib import Path
import math,json,sys
base=Path(__file__).resolve().parents[1]
j=json.loads((base/'data/witnesses.json').read_text())
fac={int(k):v for k,v in j['factors'].items()}
rows=sorted(j['rows'],key=lambda v:sum(d*d for d in v[1]))
primes=sorted(set(x for pq in fac.values() for x in pq))
def emit(name,imports,content):
    p=base/'Audit'/f'{name}.lean'
    s=''.join(f'import Audit.{t}\n' for t in imports)+'''
open Finset SemiprimeEgypt
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
namespace Audit.Data
'''+content+'\nend Audit.Data\n'
    if '--verify' in sys.argv:assert p.read_text()==s,p
    elif not p.exists() or p.read_text()!=s:p.write_text(s)
ss=''.join(f'theorem pr{p} : Nat.Prime {p} := prime_ok {math.isqrt(p)+1} (by decide +kernel)\n' for p in primes)
ss+=''.join(f'theorem sp{d} : IsSP {d} := factor pr{p} pr{q} (by decide +kernel)\n' for d,(p,q) in sorted(fac.items()))
emit('Factors',['Witness'],ss)
names=[];n=60
for j in range(0,len(rows),n):
    name=f'Records{j//n:02d}';names.append(name); ss=''
    for i,(D,ds) in enumerate(rows[j:j+n],j):
        pf=''.join(f'(put sp{d} ' for d in ds)+'nil'+')'*len(ds)
        sig=sum(x*x for x in ds)
        ss+=f'def c{i} : Cert := build {D} {len(ds)} {sig}\n    {ds}\n    {pf} (by decide +kernel)\n'
    ss+='def recs'+name[-2:]+' : List Cert := ['+', '.join(f'c{i}' for i in range(j,min(j+n,len(rows))))+']\n'
    emit(name,['Factors'],ss)
ss='def records : List Cert := '+' ++ '.join('recs'+name[-2:] for name in names)+'\n'
ss+='''
def listed := select records

theorem records_nodup : (records.map Cert.graph).Nodup :=
  distinct (by decide +kernel)

theorem listed_card : listed.card = 643 := by
  rw [listed, select, List.toFinset_card_of_nodup records_nodup, List.length_map]
  decide +kernel

theorem listed47 : #{T ∈ listed | T.card = 47} = 23 := by
  rw [listed, group_count records records_nodup]
  decide +kernel

theorem listed48 : #{T ∈ listed | T.card = 48} = 620 := by
  rw [listed, group_count records records_nodup]
  decide +kernel

theorem explicit_643 : listed.card = 643 ∧ (∀ T ∈ listed, Target T) ∧
    #{T ∈ listed | T.card = 47} = 23 ∧ #{T ∈ listed | T.card = 48} = 620 :=
  ⟨listed_card, fun _ ht => solutions records ht, listed47, listed48⟩

theorem classification_iff_upper {s : Finset (Finset ℕ)}
    (hs : ∀ T, T ∈ s ↔ Target T) : (∀ T, Target T ↔ T ∈ listed) ↔ s.card ≤ 643 := by
  have hsub : listed ⊆ s := fun T ht => (hs T).mpr (solutions records ht)
  constructor
  · intro h
    have e : s = listed := Finset.ext fun t => (hs t).trans (h t)
    exact e ▸ listed_card.le
  · intro hh
    have e : listed = s := eq_of_subset_of_card_le hsub (hh.trans listed_card.ge)
    rw [e]
    exact fun t => (hs t).symm
'''
emit('Listed',names,ss)
print('Generated and checked',len(primes),'primes',len(fac),'factors',len(rows),'rows',len(names),'chunks')
