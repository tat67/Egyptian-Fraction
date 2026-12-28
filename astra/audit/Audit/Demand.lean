import Audit.Branch

open Finset SemiprimeEgypt
namespace Audit

def Inside (S : Finset ℕ) (t : ℕ) : Prop :=
  ∀ d ∈ S, ∀ p : ℕ, p.Prime → p ∣ d → p < t
def Beyond (W : Finset ℕ) (t : ℕ) : Prop := Sealed (primes t) W
def act (S : Finset ℕ) (t : ℕ) := live S (primes t)
@[simp] theorem mem_act {S : Finset ℕ} {p t : ℕ} :
    p ∈ act S t ↔ (p.Prime ∧ p < t) ∧ due S p ≠ 0 := by simp [act, live]

variable {S W P : Finset ℕ} {t p q : ℕ}

theorem Beyond.low (h : Beyond W t) (hp : p.Prime) (hq : q.Prime)
    (hl : p < t) (hm : p*q ∈ W) : t ≤ q :=
  le_of_not_gt fun hq' =>
    h p (mem_primes.mpr ⟨hp,hl⟩) q (mem_primes.mpr ⟨hq,hq'⟩) hm

theorem Beyond.high (h : Beyond W t) (hp : p.Prime) (hq : q.Prime)
    (hl : p < q) (hm : p*q ∈ W) : t ≤ q := by
  by_contra! hlt
  exact hlt.not_ge (h.low hp hq (hl.trans hlt) hm)

theorem Beyond.openAt (h : Beyond W t) : OpenAt t ∅ W := by
  intro p q hp hq ht hq' hm
  exact (hq'.not_ge (h.low hp hq ht hm)).elim

theorem Inside.ne (h : Inside S t) (hq : q.Prime) (ht : t ≤ q) : p*q ∉ S :=
  fun hm => (h _ hm q hq (dvd_mul_left _ _)).not_ge ht

theorem Inside.due (h : Inside S t) (hq : q.Prime) (ht : t ≤ q) : Audit.due S q = 0 := by
  unfold Audit.due resid
  rw [sum_eq_zero (fun d hd => False.elim
    ((h d (mem_filter.mp hd).1 q hq (mem_filter.mp hd).2).not_ge ht)), neg_zero]

def packed (f : ℕ → ℕ) (p : ℕ) := p * f p

structure Legs (S W P : Finset ℕ) (f : ℕ → ℕ) : Prop where
  prime : ∀ p ∈ live S P, (f p).Prime
  out : ∀ p ∈ live S P, f p ∉ P
  into : ∀ p ∈ live S P, packed f p ∈ W
  inj : Set.InjOn (packed f) ↑(live S P)

theorem choose_legs (h : Ext S W) (hp : ∀ i ∈ P, Nat.Prime i) (hw : Sealed P W) :
    ∃ f : ℕ → ℕ, Legs S W P f := by
  have hn : ∀ i ∈ live S P, (nbr W i).Nonempty := fun i hi =>
    h.nonempty (hp i (mem_filter.mp hi).1) (mem_filter.mp hi).2
  let f := fun i => if hi : i ∈ live S P then Classical.choose (hn i hi) else 0
  have hf : ∀ i ∈ live S P, f i ∈ nbr W i := by
    intro i hi
    dsimp [f]; rw [dite_eq_left hi]
    exact Classical.choose_spec (hn i hi)
  have hip : ∀ i ∈ live S P, Nat.Prime i := fun i hi => hp i (mem_filter.mp hi).1
  have hm := fun i hi => (mem_nbr (hip i hi).pos).mp (hf i hi)
  have hfp := fun i hi => (h.right.nbr (hip i hi) (hf i hi)).1
  have hout : ∀ i ∈ live S P, f i ∉ P :=
    fun i hi hfi => hw i (mem_filter.mp hi).1 _ hfi (hm i hi)
  refine ⟨f, hfp,hout,hm,?_⟩
  intro i hi j hj he
  have hd : i ∣ j * f j := by rw [← show i * f i = j * f j from he]; exact dvd_mul_right _ _
  rcases prime_dvd_sp (hip j hj) (hfp j hj) (hip i hi) hd with h1 | h1
  · exact h1
  · exact (hout j hj (h1 ▸ (mem_filter.mp hi).1)).elim

theorem Legs.le {f : ℕ → ℕ} (hf : Legs S W P f) : (live S P).card ≤ W.card :=
  card_le_card_of_injOn (packed f) (fun i hi => hf.into i hi) hf.inj

theorem Ext.term_bound (h : Ext S W) (hp : ∀ i ∈ P, Nat.Prime i) (hw : Sealed P W) :
    S.card + (live S P).card ≤ 48 := by
  obtain ⟨_,hf⟩ := choose_legs h hp hw
  exact (Nat.add_le_add_left hf.le _).trans h.card

theorem Ext.act_bound (h : Ext S W) (hw : Beyond W t) :
    S.card + (act S t).card ≤ 48 := h.term_bound (fun _ hm => (mem_primes.mp hm).1) hw

theorem Legs.eq {f : ℕ → ℕ} (hf : Legs S W P f) (h : Ext S W)
    (ht : S.card + (live S P).card = 48) : (live S P).image (packed f) = W := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr hf.into)
  rw [card_image_iff.mpr hf.inj]
  have := h.card
  omega

theorem Legs.unique {f : ℕ → ℕ} (hf : Legs S W P f) (h : Ext S W)
    (hp : ∀ i ∈ P, Nat.Prime i) (ht : S.card + (live S P).card = 48) (hi : p ∈ P) :
    nbr W p = if p ∈ live S P then {f p} else ∅ := by
  ext q
  have hpr := hp p hi
  rw [mem_nbr hpr.pos]
  constructor
  · intro hm
    rw [← hf.eq h ht] at hm
    obtain ⟨i,him,he⟩ := mem_image.mp hm
    have hv := hp i (mem_filter.mp him).1
    have hd : p ∣ i * f i := by rw [show i * f i = p*q from he]; exact dvd_mul_right _ _
    have heq := (prime_dvd_sp hv (hf.prime i him) hpr hd).resolve_right
      (fun e => hf.out i him (e ▸ hi))
    subst p
    rw [ite_eq_left him,mem_singleton]
    exact (Nat.eq_of_mul_eq_mul_left hv.pos he).symm
  · split
    · next hp' =>
        rw [mem_singleton]
        rintro rfl
        exact hf.into p hp'
    · simp

theorem Legs.inverse {f : ℕ → ℕ} (hf : Legs S W P f) (h : Ext S W)
    (hp : ∀ i ∈ P, Nat.Prime i) (ht : S.card + (live S P).card = 48)
    (hi : p ∈ live S P) : due S p = (f p : ZMod p)⁻¹ := by
  have hv := (mem_filter.mp hi).1
  rw [← h.demand (hp p hv), hf.unique h hp ht hv, ite_eq_left hi, total, sum_singleton]

theorem small_mass {W : Finset ℕ} (hl : Legal W) (hw : Beyond W t) (ht : 79 ≤ t)
    (hc : W.card ≤ 48) : 0 ≤ recipSum W ∧ recipSum W < 1 := by
  unfold recipSum
  refine ⟨sum_nonneg (fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg i)), ?_⟩
  have hh : ∀ d ∈ W, (1:ℚ) / d ≤ 1 / 158 := by
    intro d hd
    obtain ⟨i,j,hi,hj,hij,rfl⟩ := hl d hd
    have hlo : 158 ≤ i*j := Nat.mul_le_mul hi.two_le (ht.trans (hw.high hi hj hij hd))
    have hv : (158 : ℚ) ≤ ((i*j : ℕ) : ℚ) := by exact_mod_cast hlo
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    simpa only [one_mul] using hv
  have he := sum_le_card_nsmul W _ _ hh
  rw [nsmul_eq_mul] at he
  have hv : (W.card : ℚ) ≤ 48 := by exact_mod_cast hc
  linarith

set_option maxHeartbeats 600000 in
/-- Terminal k=0. The selected part is integral and the remaining part is in [0,1). -/
theorem Ext.closed (h : Ext S W) (hs : Inside S t) (hw : Beyond W t)
    (ht : 79 ≤ t) (he : act S t = ∅) : W = ∅ := by
  have hloc : LocalCond S := by
    intro p hp
    have h0 : due S p = 0 := by
      by_cases hl : p < t
      · by_contra hn
        have hm : p ∈ act S t := mem_act.mpr ⟨⟨hp,hl⟩,hn⟩
        simp [he] at hm
      exact hs.due hp (le_of_not_gt hl)
    exact neg_eq_zero.mp h0
  obtain ⟨z,hz⟩ := (integral_iff_localCond S h.left).mpr hloc
  have hh := small_mass h.right hw ht (by have := h.card; omega)
  have hm := h.mass
  have h1 : (0:ℚ) < z := by linarith
  have h2 : (z:ℚ) ≤ 1 := by linarith
  have hz1 : (0:ℤ) < z := by exact_mod_cast h1
  have hz2 : z ≤ 1 := by exact_mod_cast h2
  have hz' : z = 1 := by omega
  rw [hz',Int.cast_one] at hz
  by_contra hn
  obtain ⟨d,hd⟩ := nonempty_iff_ne_empty.mpr hn
  have hlow : (1 : ℚ) / d ≤ recipSum W := single_le_sum (f := fun x : ℕ => (1:ℚ)/x) (fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg i)) hd
  have hp : (0 : ℚ) < d := by exact_mod_cast (h.right d hd).pos
  linarith [one_div_pos.mpr hp]

end Audit
