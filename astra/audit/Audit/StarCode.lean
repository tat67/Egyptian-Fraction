import Audit.Bags
open Finset SemiprimeEgypt
namespace Audit.Exec

structure StarOK (S : SetN) (t : ℕ) (R seen : SetN) (L : Paths) : Prop where
  nodup : L.Nodup
  gives : ∀ W ∈ L, ∃ f, Star.Valid S t R seen f ∧ Star.edges R f = W
  takes : ∀ f, Star.Valid S t R seen f → Star.edges R f ∈ L

variable {c : Array Bool} {S A seen : SetN} {t k i : ℕ} {l u : List ℕ} {r : Demand}

theorem starEmpty : StarOK S t ∅ seen [∅] := by
  refine ⟨by simp,?_,fun _ _ => by simp [Star.edges]⟩
  intro W hw
  rw [List.mem_singleton.mp hw]
  exact ⟨fun _ => 0,⟨⟨empty_subset _,by simp⟩,by simp,by simp⟩,by simp [Star.edges]⟩

theorem starOne : StarOK S t {i} seen [] := by
  refine ⟨by simp,by simp,?_⟩
  intro f h
  have hh := h.two (mem_singleton_self i)
  simp at hh

theorem starEmptyList (S : SetN) (t D : ℕ) (c : Array Bool) (r : Demand) (k : ℕ) (u : List ℕ) :
    StarOK S t [].toFinset u.toFinset (starPaths c t D r k [] u) := by
  cases k <;> simpa [starPaths] using (starEmpty (S := S) (t := t) (seen := u.toFinset))

set_option maxHeartbeats 900000 in
theorem Frame.paths (h : Frame c S t A r) (hl : l.Nodup) (hr : l.toFinset ⊆ A)
    (hk : l.toFinset.card ≤ k) :
    StarOK S t l.toFinset u.toFinset (starPaths c t (Star.D A) r k l u) := by
  induction k generalizing l u with
  | zero =>
    rw [List.toFinset_card_of_nodup hl] at hk
    have hz := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    subst l
    exact starEmptyList ..
  | succ k ih =>
    match l with
    | [] => exact starEmptyList ..
    | [i] => simpa [starPaths] using (starOne (S := S) (t := t) (i := i) (seen := u.toFinset))
    | i::j::xs =>
      let L := i::j::xs
      let R := L.toFinset
      let options := bags c t (Star.D A) r u i (j::xs)
      let q := fun b => Exec.label (Star.D A) r b
      let rest := fun b => starPaths c t (Star.D A) r k (without L b) (q b::u)
      have hi : i ∈ R := List.mem_toFinset.mpr List.mem_cons_self
      have child : ∀ b ∈ options,
          StarOK S t (R \ b.toFinset) (insert (q b) u.toFinset) (rest b) := by
        intro b hb
        obtain ⟨_,ho,_⟩ := h.bag hl hr hb
        have hx := card_lt_card (sdiff_ssubset ho.1
          (show b.toFinset.Nonempty from ⟨i,ho.2.1⟩))
        have hn := ih (u := q b::u) (without_nodup hl b)
          (by rw [without_set]; exact sdiff_subset.trans hr)
          (by rw [without_set]; omega)
        rw [without_set,List.toFinset_cons (l := u)] at hn
        exact hn
      have tag : ∀ b ∈ options, ∀ V ∈ rest b, ∃ f,
          Star.Tag S t R u.toFinset i b.toFinset (blockOf b (q b) ∪ V) V f := by
        intro b hb V hv
        obtain ⟨_,ho,he⟩ := h.bag hl hr hb
        obtain ⟨f,hf,rfl⟩ := (child b hb).gives _ hv
        change q b = _ at he
        rw [he] at hf ⊢
        exact ⟨_,ho.assemble h.small hr h.size hf⟩
      rw [star_step]
      refine ⟨?_,?_,?_⟩
      · apply apart_flat (bag_nodup hl)
        · intro b hb
          apply List.Nodup.map_on _ (child b hb).nodup
          intro V hv W hw heq
          obtain ⟨f,hf⟩ := tag b hb V hv
          obtain ⟨g,hg⟩ := tag b hb W hw
          change blockOf b (q b) ∪ V = blockOf b (q b) ∪ W at heq
          rw [heq] at hf
          exact (hf.unique hi hg).2
        · intro b hb d hd W hw hw'
          obtain ⟨V,hv,e⟩ := List.mem_map.mp hw
          obtain ⟨V',hv',e'⟩ := List.mem_map.mp hw'
          obtain ⟨f,hf⟩ := tag b hb V hv
          obtain ⟨g,hg⟩ := tag d hd V' hv'
          change blockOf b (q b) ∪ V = W at e
          change blockOf d (q d) ∪ V' = W at e'
          rw [e] at hf
          rw [e'] at hg
          exact subEq hl (h.bag hl hr hb).1 (h.bag hl hr hd).1 (hf.unique hi hg).1
      · intro W hw
        obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hw
        obtain ⟨V,hv,rfl⟩ := List.mem_map.mp hm
        obtain ⟨f,hf⟩ := tag b hb V hv
        exact ⟨_,hf.valid,hf.eq⟩
      · intro f hf
        obtain ⟨ho,he⟩ := hf.option h.small hr h.size hi
        obtain ⟨b,hb,heq⟩ := h.bag_of_ready hl hr ho
        have eq : q b = f i := (h.bag hl hr hb).2.2.trans (by rw [heq]; exact he)
        refine List.mem_flatMap.mpr ⟨b,hb, List.mem_map.mpr ⟨_,(child b hb).takes f ?_,?_⟩⟩
        · rw [eq,heq]
          exact hf.restrict (q := f i) rfl
        · change Star.block b.toFinset (q b) ∪ Star.edges (R \ b.toFinset) f = Star.edges R f
          rw [eq]
          exact (Star.decompose heq.symm).symm

theorem stars_ok (hc : CacheOK c) (hs : Inside S t) (hl : Legal S) (ht : 79 ≤ t)
    (hz : S.card + (act S t).card = 48) (hd : l.Nodup) (he : l.toFinset = act S t)
    (hv : ∀ p ∈ act S t, r p = (due S p).val) : Exact S t (stars c t r l) := by
  have h : Frame c S t (act S t) r := ⟨hc,filter_subset _ _,by omega,hv⟩
  have hu : Star.D (act S t) = l.prod := by
    rw [Star.D,← he,List.prod_toFinset _ hd]
    simp
  have hm := h.paths (u := []) (List.nodup_reverse.mpr hd)
    (by rw [List.toFinset_reverse,he]) (k := l.length)
    (by rw [List.toFinset_reverse,List.toFinset_card_of_nodup hd])
  rw [List.toFinset_reverse,he,List.toFinset_nil,hu] at hm
  refine ⟨hm.nodup,fun W => ⟨?_,?_⟩⟩
  · intro hw
    obtain ⟨f,hf,rfl⟩ := hm.gives W hw
    exact ⟨hf.solution hs hl hz,hf.beyond⟩
  · rintro ⟨hW,hb⟩
    obtain ⟨f,hf,rfl⟩ := Star.of_complete hW hs hb hz
    exact hm.takes f hf

end Audit.Exec
