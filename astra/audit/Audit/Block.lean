import Audit.Fibers
import Audit.Report
open Finset SemiprimeEgypt
namespace Audit.Star

variable {S A B seen : Finset ℕ} {t p q : ℕ} {f g : ℕ → ℕ}

theorem Valid.solution (h : Valid S t (act S t) ∅ f) (hs : Inside S t) (hl : Legal S)
    (hc : S.card + (act S t).card = 48) : Ext S (edges (act S t) f) := by
  have hd := inside_disjoint hs h.toLabel
  have he : Legal (S ∪ edges (act S t) f) := by
    intro d hm
    exact (mem_union.mp hm).elim (hl d) (h.legal d)
  have hcard : (S ∪ edges (act S t) f).card = 48 := by
    rw [card_union_of_disjoint hd,h.card,hc]
  refine ⟨hd,he,hcard.le,he.integral_one hcard.le (card_pos.mp (by omega)) ?_⟩
  intro i hi
  rw [resid_union hd,← total_nbr (edges (act S t) f) i]
  suffices hh : total i (nbr (edges (act S t) f) i) = due S i by rw [hh,due,add_neg_cancel]
  by_cases hlow : i < t
  · rw [h.on_low hi hlow]
    split
    · next hm => rw [total,sum_singleton,h.demand hm]
    · next hn =>
        have hz : due S i = 0 := by
          by_contra hh
          exact hn (mem_act.mpr ⟨⟨hi,hlow⟩,hh⟩)
        rw [total,sum_empty,hz]
  · have hh := le_of_not_gt hlow
    rw [h.on_high hi hh,hs.due hi hh]
    by_cases hn : (group (act S t) f i).Nonempty
    · obtain ⟨j,hj⟩ := hn
      obtain ⟨hm,heq⟩ := mem_filter.mp hj
      rw [← heq]
      exact (h.good j hm).2.2.1
    · rw [not_nonempty_iff_eq_empty.mp hn,total,sum_empty]

theorem Valid.restrict (h : Valid S t A seen f) (hq : group A f q = B) :
    Valid S t (A \ B) (insert q seen) f := by
  have outside : ∀ i ∈ A \ B, f i ≠ q := by
    intro i hi heq
    exact (mem_sdiff.mp hi).2 (hq ▸ (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,heq⟩ : i ∈ group A f q))
  refine ⟨⟨sdiff_subset.trans h.small,fun i hi => h.big i (sdiff_subset hi)⟩,?_,?_⟩
  · intro i hi
    simp [outside i hi,h.fresh i (sdiff_subset hi)]
  · intro i hi
    have he : group (A \ B) f (f i) = group A f (f i) := by
      ext j
      rw [← hq]
      simp only [group,mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun hv =>
        ⟨⟨hv.1,fun h => outside i hi (hv.2.symm.trans h.2)⟩,hv.2⟩⟩
    rw [he]
    exact h.good i (sdiff_subset hi)

def glue (B : Finset ℕ) (q : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i ∈ B then q else f i

theorem group_glue (hb : B ⊆ A) (h : Valid S t (A \ B) (insert q seen) f) :
    group A (glue B q f) q = B := by
  ext i
  rw [group,mem_filter,glue]
  by_cases hi : i ∈ B
  · simp [hi,hb hi]
  · rw [ite_eq_right hi]
    exact ⟨fun hv => False.elim (h.fresh i (mem_sdiff.mpr ⟨hv.1,hi⟩)
      (mem_insert.mpr (Or.inl hv.2))),fun hv => (hi hv).elim⟩

theorem glue_edges (hb : B ⊆ A) :
    edges A (glue B q f) = block B q ∪ edges (A \ B) f := by
  have hh : B.image (packed (glue B q f)) = block B q :=
    image_congr (fun i hi => by simp [packed,glue,show i ∈ B from hi])
  have hx : (A \ B).image (packed (glue B q f)) = edges (A \ B) f :=
    image_congr (fun i hi => by simp [packed,glue,(mem_sdiff.mp hi).2])
  unfold edges at *
  rw [← hh,← hx,← image_union,union_sdiff_of_subset hb]

theorem decompose (hb : group A f q = B) :
    edges A f = block B q ∪ edges (A \ B) f := by
  have hs : B ⊆ A := hb ▸ filter_subset (fun i => f i = q) A
  rw [← glue_edges hs]
  apply image_congr
  intro i hi
  by_cases hm : i ∈ B
  · rw [packed,packed,glue,ite_eq_left hm]
    rw [← hb] at hm
    rw [(mem_filter.mp hm).2]
  · rw [packed,packed,glue,ite_eq_right hm]

theorem Valid.join (ha : A ⊆ primes t) (hb : B ⊆ A)
    (hg : Good S t B q) (hnew : q ∉ seen)
    (h : Valid S t (A \ B) (insert q seen) f) :
    Valid S t A seen (glue B q f) := by
  refine ⟨⟨ha,?_⟩,?_,?_⟩
  · intro i hi
    unfold glue
    split
    · exact ⟨hg.1,hg.2.1⟩
    · exact h.big i (mem_sdiff.mpr ⟨hi,‹_›⟩)
  · intro i hi
    unfold glue
    split
    · exact hnew
    · exact fun hm => h.fresh i (mem_sdiff.mpr ⟨hi,‹_›⟩) (mem_insert_of_mem hm)
  · intro i hi
    by_cases hm : i ∈ B
    · have he : glue B q f i = q := ite_eq_left hm
      rw [he,group_glue hb h]
      exact hg
    have hn := mem_sdiff.mpr ⟨hi,hm⟩
    have he : glue B q f i = f i := ite_eq_right hm
    have hf : f i ≠ q := fun he => h.fresh i hn (mem_insert.mpr (Or.inl he))
    have hu : group A (glue B q f) (f i) = group (A \ B) f (f i) := by
      ext j
      simp only [group,mem_filter,mem_sdiff]
      by_cases hj : j ∈ B
      · simp [glue,hj,hf.symm]
      · simp [glue,hj]
    rw [he,hu]
    exact h.good i hn

end Audit.Star
