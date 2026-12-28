import Audit.Fixed

open Finset SemiprimeEgypt
namespace Audit
def Legal (S : Finset ℕ) := ∀ d ∈ S, IsSP d
def gain (S : Finset ℕ) : ℤ := ∑ d ∈ S, (upper d : ℤ)
def score (a : ℤ) (d : ℕ) : ℤ := (upper d : ℤ) - a

theorem upper_anti {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : upper y ≤ upper x :=
  Nat.add_le_add_right (Nat.div_le_div_left hxy hx) 1

theorem upper_rat {d : ℕ} (h : 0 < d) :
    (U : ℚ) * (1 / d) < (upper d : ℚ) ∧ (upper d : ℚ) ≤ (U : ℚ) * (1 / d) + 1 := by
  obtain ⟨ha,hb⟩ := upper_mul h
  have hd : (0 : ℚ) < d := by exact_mod_cast h
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ hd]
  refine ⟨by exact_mod_cast ha, ?_⟩
  have he : (upper d : ℚ) * d ≤ (U : ℚ) + d := by exact_mod_cast hb
  rw [← sub_le_iff_le_add, le_div_iff₀ hd, sub_mul, one_mul]
  linarith

theorem mass_bounds {S : Finset ℕ} (h : Legal S) :
    (U : ℚ) * recipSum S ≤ (gain S : ℚ) ∧
    (gain S : ℚ) ≤ (U : ℚ) * recipSum S + S.card := by
  unfold gain recipSum
  rw [Finset.mul_sum, Int.cast_sum]
  push_cast
  constructor
  · exact sum_le_sum fun x hx => (upper_rat (h x hx).pos).1.le
  · have he := sum_le_sum (s := S) (fun i hi => (upper_rat (h i hi).pos).2)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at he
    exact he

theorem Target.gain_lower {T : Finset ℕ} (h : Target T) : (U : ℤ) ≤ gain T := by
  have hv := (mass_bounds (S := T) h.1).1
  rw [h.2.2, mul_one] at hv
  exact_mod_cast hv

theorem Target.need_range {T : Finset ℕ} (h : Target T) : -48 ≤ need T ∧ need T ≤ 0 := by
  have hv := (mass_bounds (S := T) h.1).2
  rw [h.2.2, mul_one] at hv
  have h' : gain T ≤ (U : ℤ) + T.card := by exact_mod_cast hv
  have h48 := h.2.1
  have hl := h.gain_lower
  change -48 ≤ (U : ℤ) - gain T ∧ (U : ℤ) - gain T ≤ 0
  omega

structure Ext (S W : Finset ℕ) : Prop where
  apart : Disjoint S W
  sol : Target (S ∪ W)

variable {S W : Finset ℕ}
theorem Ext.left (h : Ext S W) : Legal S :=
  fun d hd => h.sol.1 d (mem_union_left _ hd)
theorem Ext.right (h : Ext S W) : Legal W :=
  fun d hd => h.sol.1 d (mem_union_right _ hd)
theorem Ext.card (h : Ext S W) : S.card + W.card ≤ 48 := by
  rw [← card_union_of_disjoint h.apart]
  exact h.sol.2.1
theorem Ext.mass (h : Ext S W) : recipSum S + recipSum W = 1 := by
  rw [recipSum, recipSum, ← sum_union h.apart]
  exact h.sol.2.2
theorem Ext.need (h : Ext S W) :
    -48 ≤ Audit.need S ∧ Audit.need S ≤ gain W := by
  have hl := h.sol.need_range
  have h0 : 0 ≤ gain W := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  change -48 ≤ (U : ℤ) - gain (S ∪ W) ∧ (U : ℤ) - gain (S ∪ W) ≤ 0 at hl
  have he : gain (S ∪ W) = gain S + gain W := sum_union h.apart
  change -48 ≤ (U : ℤ) - gain S ∧ (U : ℤ) - gain S ≤ gain W
  omega

theorem Ext.slack (h : Ext S W) {a : ℤ} (ha : 0 ≤ a) :
    Audit.need S ≤ a * (48 - (S.card : ℤ)) + ∑ d ∈ W, score a d := by
  have hc : (W.card : ℤ) ≤ 48 - (S.card : ℤ) := by have := h.card; omega
  have he : ∑ d ∈ W, score a d = gain W - (W.card : ℤ) * a := by
    simp only [score, gain, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hc ha
  rw [mul_comm a (W.card : ℤ)] at hh
  linarith [h.need.2]

theorem Ext.force (h : Ext S W) {d : ℕ} (hd : d ∈ W) :
    Ext (insert d S) (W.erase d) := by
  constructor
  · rw [disjoint_insert_left]
    exact ⟨notMem_erase _ _, h.apart.mono_right (erase_subset d W)⟩
  · rw [insert_union, ← union_insert, insert_erase hd]
    exact h.sol

end Audit
