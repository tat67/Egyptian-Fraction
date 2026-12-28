import Audit.Block

open Finset SemiprimeEgypt
namespace Audit

/-- Disjoint subtrees of an ordered list of alternatives. -/
theorem apart_flat {α β : Type} {l : List α} (h : l.Nodup) {f : α → List β}
    (hn : ∀ x ∈ l, (f x).Nodup)
    (hd : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ f x, z ∈ f y → x = y) :
    (l.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨hn,h.imp_of_mem ?_⟩
  intro x y hx hy hne
  exact List.disjoint_left.mpr (fun {z} hz hz' => hne (hd x hx y hy z hz hz'))

namespace Star

variable {S A B C R V W seen : Finset ℕ} {t i : ℕ} {f g : ℕ → ℕ}

def Ready (S : Finset ℕ) (t : ℕ) (A R seen : Finset ℕ) (i : ℕ) (B : Finset ℕ) : Prop :=
  B ⊆ R ∧ i ∈ B ∧ Gate S t A B (center S A B) ∧ center S A B ∉ seen

noncomputable def options (S : Finset ℕ) (t : ℕ) (A R seen : Finset ℕ) (i : ℕ) :
    List (Finset ℕ) := by
  classical
  exact (R.powerset.filter (Ready S t A R seen i)).toList

theorem in_options : B ∈ options S t A R seen i ↔ Ready S t A R seen i B := by
  classical
  rw [options,mem_toList,mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

theorem options_nodup : (options S t A R seen i).Nodup := nodup_toList _

theorem Valid.option (h : Valid S t R seen f) (ha : A ⊆ primes t)
    (hr : R ⊆ A) (hc : A.card < t) (hi : i ∈ R) :
    Ready S t A R seen i (group R f (f i)) ∧ center S A (group R f (f i)) = f i := by
  have hb : group R f (f i) ⊆ R := filter_subset _ _
  have hm : i ∈ group R f (f i) := mem_filter.mpr ⟨hi,rfl⟩
  have he := (gate_iff ha (hb.trans hr) (show (group R f (f i)).Nonempty from ⟨i,hm⟩)
    ((card_le_card (hb.trans hr)).trans_lt hc)).mpr (h.good i hi)
  have hx := he.2.2.2.1
  exact ⟨⟨hb,hm,hx ▸ he,hx ▸ h.fresh _ hi⟩,hx.symm⟩

structure Tag (S : Finset ℕ) (t : ℕ) (R seen : Finset ℕ) (i : ℕ) (B W V : Finset ℕ)
    (f : ℕ → ℕ) : Prop where
  valid : Valid S t R seen f
  eq : edges R f = W
  chosen : group R f (f i) = B
  below : edges (R \ B) f = V

theorem Ready.assemble (ho : Ready S t A R seen i B) (ha : A ⊆ primes t)
    (hr : R ⊆ A) (hc : A.card < t)
    (hv : Valid S t (R \ B) (insert (center S A B) seen) f) :
    Tag S t R seen i B (block B (center S A B) ∪ edges (R \ B) f)
      (edges (R \ B) f) (glue B (center S A B) f) := by
  obtain ⟨hb,hi,hg,hnew⟩ := ho
  have hh := (gate_iff ha (hb.trans hr) (show B.Nonempty from ⟨i,hi⟩)
      ((card_le_card (hb.trans hr)).trans_lt hc)).mp hg
  refine ⟨hv.join (hr.trans ha) hb hh hnew,glue_edges hb,?_,?_⟩
  · have he : glue B (center S A B) f i = center S A B := ite_eq_left hi
    rw [he, group_glue hb hv]
  · apply image_congr
    intro j hj
    rw [packed,packed,glue,ite_eq_right (mem_sdiff.mp hj).2]

theorem Tag.unique {V' : Finset ℕ} (hi : i ∈ R) (h : Tag S t R seen i B W V f)
    (h' : Tag S t R seen i C W V' g) : B = C ∧ V = V' := by
  have eq := h.valid.any_eq h'.valid.toLabel (h.eq.trans h'.eq.symm)
  have hb : B = C := by
    rw [← h.chosen,← h'.chosen,eq i hi]
    exact filter_congr fun j hj => by rw [eq j hj]
  subst C
  refine ⟨rfl,?_⟩
  rw [← h.below,← h'.below]
  exact image_congr fun j hj => by rw [packed,packed,eq j (sdiff_subset hj)]

end Star
end Audit
