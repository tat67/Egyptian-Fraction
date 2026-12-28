import Audit.Demand

open Finset SemiprimeEgypt
namespace Audit
variable {S W : Finset ℕ} {t q : ℕ}

def spare (S : Finset ℕ) (t : ℕ) := 48 - S.card - (act S t).card
def budget (S : Finset ℕ) (t : ℕ) :=
  spare S t * (U/2) + ∑ p ∈ act S t, upper p
def last (S : Finset ℕ) (t : ℕ) :=
  if 0 < Audit.need S then ((budget S t : ℤ) / Audit.need S).toNat else 48 * (1-recipSum S).den

theorem Beyond.mono (h : Beyond W q) (ht : t ≤ q) : Beyond W t := by
  have hsub : primes t ⊆ primes q := fun _ hm =>
    mem_primes.mpr ⟨(mem_primes.mp hm).1,lt_of_lt_of_le (mem_primes.mp hm).2 ht⟩
  exact fun _ hi _ hj => h _ (hsub hi) _ (hsub hj)

theorem Ext.true_debt (h : Ext S W) : (Audit.need S : ℚ) ≤ (U : ℚ) * recipSum W := by
  change ((↑U - gain S : ℤ) : ℚ) ≤ _
  push_cast
  have hh := (mass_bounds h.left).1
  have he := h.mass
  rw [show recipSum W = 1 - recipSum S by linarith, mul_sub,mul_one]
  linarith

theorem scaled_le {x y d : ℕ} (hy : 0 < y) (hd : 0 < d) (hx : x*y ≤ d) :
    (x : ℚ) * (1 / d) ≤ 1 / y := by
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hy),
      one_mul]
  exact_mod_cast hx

theorem Beyond.den (hw : Beyond W q) (hl : Legal W) (d : ℕ) (hd : d ∈ W) :
    q*2 ≤ d := by
  obtain ⟨p,r,hp,hr,hl',rfl⟩ := hl d hd
  rw [Nat.mul_comm q 2]
  exact Nat.mul_le_mul hp.two_le (hw.high hp hr hl' hd)

theorem scaled_half (hw : Beyond W q) (hl : Legal W) (d : ℕ) (hd : d ∈ W) :
    (U : ℚ) * q * (1 / d) ≤ ((U/2 : ℕ) : ℚ) := by
  rw [mul_assoc]
  have h := scaled_le (by decide : 0 < 2) (hl d hd).pos (hw.den hl d hd)
  have hv : (U : ℚ) * (1/2) = ((U/2 : ℕ) : ℚ) := by norm_num [U]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg U)).trans hv.le

set_option maxHeartbeats 600000 in
theorem Ext.budget (h : Ext S W) (hw : Beyond W q) (ht : t ≤ q) :
    (U : ℚ) * q * recipSum W ≤ (Audit.budget S t : ℚ) := by
  obtain ⟨f,hf⟩ := choose_legs h (P := primes t) (fun _ hi => (mem_primes.mp hi).1) (hw.mono ht)
  let L := (act S t).image (packed f)
  have hL : L ⊆ W := image_subset_iff.mpr hf.into
  have hLc : L.card = (act S t).card := card_image_iff.mpr hf.inj
  have hc : (W \ L).card ≤ spare S t := by
    rw [card_sdiff_of_subset hL,hLc,spare]
    have := h.card
    omega
  have hd : ∑ d ∈ W \ L, (U : ℚ) * q * (1 / d) ≤ ((spare S t * (U/2) : ℕ) : ℚ) := by
    have hh := sum_le_card_nsmul (W \ L) (fun d : ℕ => (U : ℚ) * q * (1 / (d:ℚ)))
      ((U/2 : ℕ) : ℚ) (fun d hm => scaled_half hw h.right d (mem_sdiff.mp hm).1)
    rw [nsmul_eq_mul] at hh
    exact hh.trans (by exact_mod_cast Nat.mul_le_mul_right (U/2) hc)
  have he : ∑ d ∈ L, (U : ℚ) * q * (1 / d) ≤ ((∑ p ∈ act S t, upper p : ℕ) : ℚ) := by
    unfold L act
    rw [sum_image hf.inj, Nat.cast_sum]
    refine sum_le_sum ?_
    intro p hp
    have hi := (mem_act.mp hp).1
    have hlow := hw.low hi.1 (hf.prime p hp) (lt_of_lt_of_le hi.2 ht) (hf.into p hp)
    have hpos := Nat.mul_pos hi.1.pos (hf.prime p hp).pos
    have hscale := scaled_le hi.1.pos hpos
      (show q*p ≤ p * f p by rw [Nat.mul_comm q]; exact Nat.mul_le_mul_left _ hlow)
    rw [packed, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg U)).trans (upper_rat hi.1.pos).1.le
  rw [recipSum, mul_sum, ← sum_sdiff hL, Audit.budget, Nat.cast_add]
  exact add_le_add hd he

theorem Ext.positive_bound (h : Ext S W) (hw : Beyond W q) (ht : t ≤ q)
    (hn : 0 < Audit.need S) : q ≤ ((Audit.budget S t : ℤ)/Audit.need S).toNat := by
  have hh := mul_le_mul_of_nonneg_left h.true_debt (Nat.cast_nonneg q : (0:ℚ) ≤ q)
  rw [← mul_assoc, mul_comm (q:ℚ) (U:ℚ)] at hh
  have hv := hh.trans (h.budget hw ht)
  have hc : (q : ℤ) * Audit.need S ≤ (Audit.budget S t : ℤ) := by exact_mod_cast hv
  have hz := (Int.le_ediv_iff_mul_le hn).mpr hc
  omega

/-- Total mathematical continuation for the C++ positive-need guard. -/
theorem Ext.exact_bound (h : Ext S W) (hw : Beyond W q) (hne : W.Nonempty) :
    q ≤ 48 * (1-recipSum S).den := by
  let r := 1 - recipSum S
  have hr : r = recipSum W := by unfold r; linarith [h.mass]
  have hp : 0 < r := by
    rw [hr,recipSum]
    exact sum_pos (fun d hd => one_div_pos.mpr (by exact_mod_cast (h.right d hd).pos)) hne
  have hnum : (1:ℚ) ≤ r.num := by exact_mod_cast (show (1:ℤ) ≤ r.num by have := Rat.num_pos.mpr hp; omega)
  have hq : (q:ℚ)*r ≤ 48 := by
    rw [hr,recipSum,mul_sum]
    have hh : ∀ d ∈ W, (q : ℚ) * (1 / d) ≤ 1 := by
      intro d hd
      have hv := hw.den h.right d hd
      simpa using (scaled_le (by decide : 0 < 1) (h.right d hd).pos (show q*1 ≤ d by omega))
    have hc := sum_le_card_nsmul W _ _ hh
    rw [nsmul_eq_mul,mul_one] at hc
    exact hc.trans (by exact_mod_cast (show W.card ≤ 48 by have := h.card; omega))
  have hz := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg r.den)
  rw [mul_assoc, Rat.mul_den_eq_num] at hz
  have hz' := (le_mul_of_one_le_right (Nat.cast_nonneg q) hnum).trans hz
  change q ≤ 48*r.den
  exact_mod_cast hz'

theorem Ext.last (h : Ext S W) (hw : Beyond W q) (ht : t ≤ q) (hne : W.Nonempty) :
    q ≤ Audit.last S t := by
  unfold Audit.last
  split
  · exact h.positive_bound hw ht ‹_›
  · exact h.exact_bound hw hne

theorem last_guard {cap primeBack : ℕ} (hg : cap < primeBack) (he : q ≤ cap) :
    q < primeBack := he.trans_lt hg

end Audit
