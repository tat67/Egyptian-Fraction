import Audit.Choices

open Finset SemiprimeEgypt
namespace Audit.Star

/-- The pivot may depend on an arbitrary ordering of the original demand vector. -/
structure Pick where
  choose : Finset ℕ → ℕ
  inside : ∀ R, R.Nonempty → choose R ∈ R

noncomputable def greatest : Pick :=
  ⟨fun R => if h : R.Nonempty then R.max' h else 0,fun R h => by
    rw [dite_eq_left h]; exact R.max'_mem h⟩

noncomputable def split (π : Pick) (S : Finset ℕ) (t : ℕ) (A : Finset ℕ) :
    ℕ → Finset ℕ → Finset ℕ → List (Finset ℕ)
  | 0,R,_ => if R = ∅ then [∅] else []
  | k+1,R,seen =>
    if R = ∅ then [∅] else if R.card = 1 then [] else
    (options S t A R seen (π.choose R)).flatMap fun B =>
      let q := center S A B
      (split π S t A k (R \ B) (insert q seen)).map (block B q ∪ ·)

variable {S A B C R V W seen : Finset ℕ} {t i k : ℕ} {f g : ℕ → ℕ}
variable (π : Pick)

theorem split_empty (S A seen : Finset ℕ) (t k : ℕ) :
    split π S t A k ∅ seen = [∅] := by cases k <;> simp [split]

theorem Valid.two (h : Valid S t R seen f) (hi : i ∈ R) : 2 ≤ R.card := by
  have hb : group R f (f i) ⊆ R := filter_subset _ _
  have hn : (group R f (f i)).Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  exact (no_singleton (hb.trans h.small) (h.good i hi) hn).trans (card_le_card hb)

theorem produces (ha : A ⊆ primes t) (hr : R ⊆ A) (hc : A.card < t)
    (h : W ∈ split π S t A k R seen) :
    ∃ f, Valid S t R seen f ∧ edges R f = W := by
  induction k generalizing R seen W with
  | zero =>
    by_cases he : R = ∅
    · subst R
      simp [split] at h
      subst W
      exact ⟨fun _ => 0,⟨⟨empty_subset _,by simp⟩,by simp,by simp⟩,by simp [edges]⟩
    · simp [split,he] at h
  | succ k ih =>
    by_cases he : R = ∅
    · subst R
      simp [split] at h
      subst W
      exact ⟨fun _ => 0,⟨⟨empty_subset _,by simp⟩,by simp,by simp⟩,by simp [edges]⟩
    rw [split,ite_eq_right he] at h
    split at h
    · contradiction
    obtain ⟨B,hb,hb'⟩ := List.mem_flatMap.mp h
    obtain ⟨V,hv,rfl⟩ := List.mem_map.mp hb'
    obtain ⟨f,hf,rfl⟩ := ih (sdiff_subset.trans hr) hv
    have hh := (in_options.mp hb).assemble ha hr hc hf
    exact ⟨_,hh.valid,hh.eq⟩

theorem reaches (ha : A ⊆ primes t) (hr : R ⊆ A) (hc : A.card < t)
    (hk : R.card ≤ k) (h : Valid S t R seen f) :
    edges R f ∈ split π S t A k R seen := by
  induction k generalizing R seen with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst R; simp [split,edges]
  | succ k ih =>
    by_cases he : R = ∅
    · subst R; simp [split,edges]
    have hi := π.inside R (nonempty_of_ne_empty he)
    have hn := h.two hi
    have hu := h.option ha hr hc hi
    let B := group R f (f (π.choose R))
    have hb : B ⊆ R := hu.1.1
    have hh := card_lt_card (sdiff_ssubset hb (show B.Nonempty from ⟨_,hu.1.2.1⟩))
    have hk' : (R \ B).card ≤ k := by omega
    rw [split,ite_eq_right he,ite_eq_right (by omega : R.card ≠ 1)]
    apply List.mem_flatMap.mpr
    refine ⟨B,in_options.mpr hu.1,?_⟩
    have ht := ih (sdiff_subset.trans hr) hk' (h.restrict (q := f (π.choose R)) rfl)
    apply List.mem_map.mpr
    rw [show center S A B = f (π.choose R) from hu.2]
    exact ⟨_,ht,(decompose (f := f) (A := R) (q := f (π.choose R)) rfl).symm⟩

theorem unique (ha : A ⊆ primes t) (hr : R ⊆ A) (hc : A.card < t) :
    (split π S t A k R seen).Nodup := by
  induction k generalizing R seen with
  | zero => rw [split]; split <;> simp
  | succ k ih =>
    by_cases he : R = ∅
    · simp [he,split_empty]
    have hi := π.inside R (nonempty_of_ne_empty he)
    rw [split,ite_eq_right he]
    split
    · simp
    apply apart_flat options_nodup
    · intro B hb
      apply List.Nodup.map_on _ (ih (sdiff_subset.trans hr))
      intro V hV V' hV' heq
      obtain ⟨f,hf,rfl⟩ := produces π ha (sdiff_subset.trans hr) hc hV
      obtain ⟨g,hg,rfl⟩ := produces π ha (sdiff_subset.trans hr) hc hV'
      have h1 := (in_options.mp hb).assemble ha hr hc hf
      have h2 := (in_options.mp hb).assemble ha hr hc hg
      rw [heq] at h1
      exact (h1.unique hi h2).2
    · intro B hb C hc' W hW hW'
      obtain ⟨V,hv,hv'⟩ := List.mem_map.mp hW
      obtain ⟨V',hv2,hv2'⟩ := List.mem_map.mp hW'
      obtain ⟨f,hf,rfl⟩ := produces π ha (sdiff_subset.trans hr) hc hv
      obtain ⟨g,hg,rfl⟩ := produces π ha (sdiff_subset.trans hr) hc hv2
      have h1 := (in_options.mp hb).assemble ha hr hc hf
      have h2 := (in_options.mp hc').assemble ha hr hc hg
      rw [hv'] at h1
      rw [hv2'] at h2
      exact (h1.unique hi h2).1

noncomputable def run (π : Pick) (S : Finset ℕ) (t : ℕ) :=
  split π S t (act S t) (act S t).card (act S t) ∅

theorem exact_stars (hs : Inside S t) (hl : Legal S) (ht : 79 ≤ t)
    (hc : S.card + (act S t).card = 48) :
    (run π S t).Nodup ∧ (∀ W, W ∈ run π S t ↔ Ext S W ∧ Beyond W t) := by
  have ha : act S t ⊆ primes t := filter_subset _ _
  have hh : (act S t).card < t := by omega
  refine ⟨unique π ha (Subset.refl _) hh,fun V => ⟨?_,?_⟩⟩
  · intro hv
    obtain ⟨f,hf,rfl⟩ := produces π ha (Subset.refl _) hh hv
    exact ⟨hf.solution hs hl hc,hf.beyond⟩
  · rintro ⟨h,hw⟩
    obtain ⟨f,hf,rfl⟩ := of_complete h hs hw hc
    exact reaches π ha (Subset.refl _) hh le_rfl hf

end Audit.Star
