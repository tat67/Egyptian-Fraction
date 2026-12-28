from reconstruct import ROOT, P, E, A, U, score, verify
import sys,json
def packed(xs):
    assert all(-2**63<=x<2**63 for x in xs)
    return hex(sum((x+2**63)<<(64*r) for r,x in enumerate(xs)))
def emit(name,text):
    p=ROOT/'Audit'/(name+'.lean')
    if '--verify' in sys.argv:assert p.read_text()==text,p
    elif not p.exists() or p.read_text()!=text:p.write_text(text)
def build(case):
    verify(case)
    name='Use221' if case['use'] else 'Skip221'
    w=dict(zip(E,case['left'],strict=True))
    for p,q in E:w[q,p]=score(p,q)+(case['bonus'] if p*q==221 else 0)-w[p,q]
    ss='''import Audit.Dual
set_option maxHeartbeats 40000000
set_option maxRecDepth 20000
namespace Audit.Dual.'''+name+'''
def weights : ℕ → ℕ
'''
    for p in P:ss+=f'  | {p} => {packed([w.get((p,q),0) for q in range(72)])}\n'
    ss+='  | _ => 0\n\ndef trace : ℕ → Trace\n'
    M={}
    for p in P:
        z=[0]+[score(p,73)]*(p-1)
        expr='.base'
        for q in P:
            if p==q:continue
            v=pow(q,-1,p)
            z=[max(z[r],z[(r-v)%p]+w[p,q]) for r in range(p)]
            expr=f'.step {q} {v} {packed(z)}\n    ({expr})'
        M[p]=z[0]
        ss+=f'  | {p} => {expr}\n'
    ss+='  | _ => .base\n\ndef bound : ℕ → ℤ\n'
    for p in P:ss+=f'  | {p} => {M[p]}\n'
    ss+=f'''  | _ => 0

def book : Book := ⟨fun p => word (weights p),trace,bound,{case["bonus"]}⟩

theorem accepted : accept book = true := by decide +kernel

theorem gap : 45*price + cost book < (U : ℤ) + (if {str(bool(case["use"])).lower()} then book.bonus else 0) := by
  decide +kernel
end Audit.Dual.{name}
'''
    emit(name,ss)
cases=json.loads((ROOT/'data/lower46.json').read_text())
for d in cases:build(d)
emit("Minimum",'''import Audit.Use221
import Audit.Skip221
import Audit.Listed

open Finset
namespace Audit
theorem lower46 {T : Finset ℕ} (hs : Target T) : 46 ≤ T.card := by
  by_cases h : 221 ∈ T
  · exact Dual.case_bound (u := true) Dual.Use221.accepted Dual.Use221.gap hs (decide_eq_true h)
  · exact Dual.case_bound (u := false) Dual.Skip221.accepted Dual.Skip221.gap hs (decide_eq_false h)

theorem minimum_window :
    (∃ T, Target T ∧ T.card = 47) ∧ (∀ T, Target T → 46 ≤ T.card) := by
  have h := Data.listed47
  have hn : 0 < #{T ∈ Data.listed | T.card = 47} := by omega
  obtain ⟨T,hT⟩ := card_pos.mp hn
  have ⟨ht,hc⟩ := mem_filter.mp hT
  exact ⟨⟨T,Data.explicit_643.2.1 T ht,hc⟩,fun _ h => lower46 h⟩
end Audit
''')
