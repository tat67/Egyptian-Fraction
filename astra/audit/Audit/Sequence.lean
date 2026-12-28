import Audit.Walk
open Finset SemiprimeEgypt
namespace Audit

def desc (t : ℕ) : List ℕ := ((List.range t).filter (fun i => decide i.Prime)).reverse
def column (q : ℕ) : List ℕ := (desc q).map (· * q)
def coreOrder (t : ℕ) : List ℕ := (desc t).flatMap column

variable {t p q d : ℕ} {S W : SetN}
@[simp] theorem mem_desc : p ∈ desc t ↔ p.Prime ∧ p < t := by simp [desc,and_comm]
theorem nodup_desc (t : ℕ) : (desc t).Nodup :=
  List.nodup_reverse.mpr (List.nodup_range.filter _)
theorem column_ok (hq : q.Prime) : Current q (column q) := by
  refine ⟨(nodup_desc q).map (fun _ _ he => Nat.eq_of_mul_eq_mul_right hq.pos he),?_⟩
  intro e
  simp only [column,List.mem_map,mem_desc,mem_primes]
  exact ⟨fun ⟨i,hi,he⟩ => ⟨i,hi,he.symm⟩,fun ⟨i,hi,he⟩ => ⟨i,hi,he.symm⟩⟩

theorem mem_core : d ∈ coreOrder t ↔ Internal t d := by
  rw [coreOrder,List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,hd⟩
    obtain ⟨hp,hl⟩ := mem_desc.mp hi
    obtain ⟨j,hj,he⟩ := ((column_ok hp).2 _).mp hd
    obtain ⟨hj,hl'⟩ := mem_primes.mp hj
    exact ⟨j,i,hj,hp,hl',hl,he⟩
  · rintro ⟨i,j,hi,hj,hlt,ht,rfl⟩
    exact ⟨j,mem_desc.mpr ⟨hj,ht⟩,((column_ok hj).2 _).mpr ⟨i,mem_primes.mpr ⟨hi,hlt⟩,rfl⟩⟩

theorem nodup_core (t : ℕ) : (coreOrder t).Nodup := by
  apply apart_flat (nodup_desc t) (fun _ hi => (column_ok (mem_desc.mp hi).1).1)
  intro i hi j hj e he he'
  have hip := (mem_desc.mp hi).1
  have hjp := (mem_desc.mp hj).1
  obtain ⟨a,ha,he⟩ := ((column_ok hip).2 _).mp he
  obtain ⟨b,hb,he'⟩ := ((column_ok hjp).2 _).mp he'
  obtain ⟨hap,halt⟩ := mem_primes.mp ha
  obtain ⟨hbp,hblt⟩ := mem_primes.mp hb
  exact (ordered_unique hap hip hbp hjp halt hblt (he.symm.trans he')).2

theorem all_open (hl : Legal W) (t : ℕ) : OpenAt t (coreOrder t).toFinset W := by
  intro i j hi hj hi' hj' hm
  have hne := (hl.nbr hi ((mem_nbr hi.pos).mpr hm)).2
  rw [List.mem_toFinset,mem_core]
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact ⟨j,i,hj,hi,hh,hi',mul_comm _ _⟩
  · exact ⟨i,j,hi,hj,hh,hj',rfl⟩

theorem composite_skip (hn : ¬ t.Prime) : Beyond W t ↔ Beyond W (t+1) := by
  have e : primes (t+1) = primes t := by
    ext i
    simp only [mem_primes]
    constructor
    · exact fun ⟨h,h'⟩ => ⟨h,lt_of_le_of_ne (Nat.lt_succ_iff.mp h') (fun he => hn (he ▸ h))⟩
    · exact fun ⟨h,h'⟩ => ⟨h,Nat.lt_succ_of_lt h'⟩
  rw [Beyond,Beyond,e]

noncomputable def tail (π : Star.Pick) (policy : Policy) : ℕ → SetN → ℕ → Paths
  | 0, S, t => Direct.run π S t
  | k+1,S,t => by
    classical
    exact if ¬ Safe S t then [] else
      if act S t = ∅ then (if need S ≤ 0 then [∅] else []) else
      if S.card + (act S t).card = 48 then Direct.run π S t else
      if t.Prime then walk policy (t+1) (fun Y => tail π policy k Y (t+1)) (column t) S
      else tail π policy k S (t+1)

theorem tail_exact (π : Star.Pick) (policy : Policy) (k : ℕ)
    (hs : Inside S t) (hl : Legal S) (ht : 79 ≤ t) :
    Exact S t (tail π policy k S t) := by
  classical
  induction k generalizing S t with
  | zero => exact Direct.exact_direct π hs hl ht
  | succ k ih =>
    rw [tail]
    split
    · exact Exact.fail ‹_›
    next hn =>
      have hc := not_not.mp hn
      split
      · exact Exact.report hs hl ht hc ‹_›
      split
      · exact Direct.exact_direct π hs hl ht
      have ht' := ht.trans (Nat.le_succ t)
      split
      · next hp =>
        have hv := column_ok hp
        have hN : ∀ d ∈ column t, d ∉ S := by
          intro d hd
          obtain ⟨p,_,rfl⟩ := (hv.2 d).mp hd
          exact hs.ne hp le_rfl
        have h := walk_exact policy (t := t+1)
          (finish := fun Y => tail π policy k Y (t+1)) (by omega)
          (fun _ hy hs' => ih hs' hy ht') hv.1 (hv.internal hp) hl (hs.mono (Nat.le_succ _)) hN
        refine ⟨h.raw,fun V => ?_⟩
        rw [h.spec]
        exact and_congr_right (fun he => current_open hv hp he.right)
      · next hnp =>
          have h := ih (hs.mono (Nat.le_succ _)) hl ht'
          exact ⟨h.raw,fun V => (h.spec V).trans (and_congr_right
            fun _ => (composite_skip hnp).symm)⟩

end Audit
