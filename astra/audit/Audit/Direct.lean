import Audit.Dispatch
open Finset SemiprimeEgypt
namespace Audit
namespace Direct

def Visit (S : SetN) (t : ℕ) (x : Route) : Prop :=
  Entry t x ∧ x.1 ≤ last S t ∧ x.2.Nonempty ∧ Safe (takeRow S x) (x.1+1) ∧
  (spare S t < 2 → x.2 ⊆ act S t)

noncomputable def choices (S : SetN) (t : ℕ) : List Route := by
  classical
  exact (((range (last S t + 1)).biUnion fun q =>
    (primes q).powerset.image (fun B => (q,B))).filter (Visit S t)).toList

variable {S W : SetN} {t k : ℕ} {x : Route}

theorem visits : x ∈ choices S t ↔ Visit S t x := by
  classical
  rw [choices,mem_toList,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact mem_biUnion.mpr ⟨x.1,mem_range.mpr (Nat.lt_succ_of_le h.2.1),
    mem_image.mpr ⟨x.2,mem_powerset.mpr h.1.2.2,rfl⟩⟩

theorem routes (hs : Inside S t) (ha : act S t ≠ ∅) : Routes S t (choices S t) := by
  refine ⟨nodup_toList _,fun _ hx => (visits.mp hx).1,fun _ hx _ _ _ => (visits.mp hx).2.2.1,?_⟩
  intro V he hw
  have hn : V.Nonempty := by
    obtain ⟨p,hp⟩ := nonempty_of_ne_empty ha
    obtain ⟨⟨hpr,_⟩,hr⟩ := mem_act.mp hp
    obtain ⟨q,hq⟩ := he.nonempty hpr hr
    exact ⟨p*q,(mem_nbr hpr.pos).mp hq⟩
  obtain ⟨q,hq,hb,hne⟩ := he.right.first hn
  have hlo := hw.minimal hq hne
  refine ⟨q,hb,visits.mpr ⟨⟨hq,hlo,row_subset _ _⟩,he.last hb hlo hn,hne,
      (he.shift (row_block V q)).safe (hb.strip he.right),?_⟩⟩
  intro hg i hi
  obtain ⟨⟨hp,hl⟩,hm⟩ := mem_row.mp hi
  exact he.skipped hs hlo hp hq hl hb hm hg

noncomputable def walk (π : Star.Pick) : ℕ → SetN → ℕ → Paths
  | 0,_,_ => []
  | k+1,S,t => by
    classical
    exact if ¬ Safe S t then [] else
      if act S t = ∅ then (if need S ≤ 0 then [∅] else []) else
      if S.card + (act S t).card = 48 then Star.run π S t else
      dispatch S (choices S t) (walk π k)

theorem correct (π : Star.Pick) (hs : Inside S t) (hl : Legal S) (ht : 79 ≤ t)
    (hk : 48 < S.card+k) : Exact S t (walk π k S t) := by
  classical
  induction k generalizing S t with
  | zero =>
    apply Exact.fail
    intro he
    have := he.1; omega
  | succ k ih =>
    rw [walk]
    split
    · exact Exact.fail ‹_›
    next hn =>
      have hc := not_not.mp hn
      split
      · exact Exact.report hs hl ht hc ‹_›
      next ha =>
        split
        · next he =>
            have hd := Star.exact_stars π hs hl ht he
            exact ⟨hd.1,hd.2⟩
        apply (routes hs ha).exact hs
        intro y hy
        have hv := visits.mp hy
        have hin := hv.1.increase hs hv.2.2.1
        exact ih (hv.1.inside hs) (hv.1.legal hl) (by have := hv.1.2.1; omega) (by omega)

noncomputable def run (π : Star.Pick) := walk π 49

theorem exact_direct (π : Star.Pick) (hs : Inside S t) (hl : Legal S) (ht : 79 ≤ t) :
    Exact S t (run π S t) := correct π hs hl ht (by omega)

theorem cutoff_covers (hs : Inside S t) (ha : act S t ≠ ∅)
    (he : Ext S W) (hw : Beyond W t) {back : ℕ} (h : last S t < back) :
    ∃ q, t ≤ q ∧ q ≤ last S t ∧ q < back ∧ q.Prime ∧ (row W q).Nonempty ∧ Beyond W q := by
  obtain ⟨q,hq,hv⟩ := (routes hs ha).covers W he hw
  have hd := visits.mp hv
  exact ⟨q,hd.1.2.1,hd.2.1,hd.2.1.trans_lt h,hd.1.1,hd.2.2.1,hq⟩

end Direct
end Audit
