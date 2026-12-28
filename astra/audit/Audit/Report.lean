import Audit.Demand

open Finset SemiprimeEgypt
namespace Audit

def tiny : Finset ℕ := {6,10,14,15,21,22,26}

theorem below30 {d : ℕ} (h : IsSP d) (hl : d < 30) : d ∈ tiny := by
  obtain ⟨p,q,hp,hq,hlt,rfl⟩ := h
  have he : q ≤ p*q := Nat.le_mul_of_pos_left q hp.pos
  have hh : (List.range 30).all (fun i => (List.range 30).all fun j =>
      decide (Nat.Prime i → Nat.Prime j → i < j → i*j < 30 → i*j ∈ tiny)) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hh
  exact hh p (hlt.trans_le he |>.trans hl) q (he.trans_lt hl) hp hq hlt hl

def excess (d : ℕ) : ℚ := (1:ℚ)/d - 1/30

theorem tiny_sum : ∑ d ∈ tiny, excess d < 2/5 := by
  norm_num [tiny,excess]

variable {S W : Finset ℕ} {t : ℕ}

theorem Legal.mass_lt (h : Legal S) (hc : S.card ≤ 48) : recipSum S < 2 := by
  have he : ∑ d ∈ S, excess d ≤ ∑ d ∈ tiny, excess d := by
    apply le_trans (b := ∑ d ∈ S.filter (· < 30), excess d)
    · apply sum_le_sum_of_subset_of_nonpos (filter_subset _ _)
      intro d hd hn
      have hg : 30 ≤ d := Nat.le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hd,h⟩))
      have hp : (30:ℚ) ≤ d := by exact_mod_cast hg
      rw [excess,sub_nonpos,div_le_div_iff₀ (by linarith) (by norm_num)]
      simpa using hp
    · refine sum_le_sum_of_subset_of_nonneg
        (fun d hd => below30 (h d (mem_filter.mp hd).1) (mem_filter.mp hd).2) ?_
      intro d hd _
      have ht : 0 < d ∧ d < 30 := by
        simp only [tiny,mem_insert,mem_singleton] at hd
        omega
      have h0 : (0:ℚ) < d := by exact_mod_cast ht.1
      have hv : (d:ℚ) < 30 := by exact_mod_cast ht.2
      rw [excess,sub_nonneg,div_le_div_iff₀ (by norm_num) h0]
      simpa using hv.le
  have hh := he.trans_lt tiny_sum
  simp only [excess, sum_sub_distrib, sum_const,nsmul_eq_mul] at hh
  have hv : (S.card : ℚ) ≤ 48 := by exact_mod_cast hc
  unfold recipSum
  linarith

theorem Legal.integral_one (h : Legal S) (hc : S.card ≤ 48) (hne : S.Nonempty)
    (hl : LocalCond S) : recipSum S = 1 := by
  obtain ⟨z,hz⟩ := (integral_iff_localCond S h).mpr hl
  have hp : 0 < recipSum S :=
    sum_pos (fun d hd => one_div_pos.mpr (by exact_mod_cast (h d hd).pos)) hne
  have hu := h.mass_lt hc
  rw [hz] at hp hu
  have hp' : 0 < z := by exact_mod_cast hp
  have hu' : z < 2 := by exact_mod_cast hu
  rw [hz,show z = 1 by omega,Int.cast_one]

theorem Legal.emit (h : Legal S) (hc : S.card ≤ 48) (hs : Inside S t)
    (he : act S t = ∅) (hn : need S ≤ 0) : Target S := by
  have hne : S.Nonempty := by
    by_contra hh
    simp [not_nonempty_iff_eq_empty.mp hh,need,U] at hn
  refine ⟨h,hc,h.integral_one hc hne ?_⟩
  intro p hp
  have hz : due S p = 0 := by
    by_cases hlt : p < t
    · by_contra hnr
      have hm : p ∈ act S t := mem_act.mpr ⟨⟨hp,hlt⟩,hnr⟩
      simp [he] at hm
    exact hs.due hp (le_of_not_gt hlt)
  exact neg_eq_zero.mp hz

theorem Ext.emit_iff (h : Ext S W) (hs : Inside S t) (hw : Beyond W t)
    (ht : 79 ≤ t) (he : act S t = ∅) : W = ∅ ∧ Audit.need S ≤ 0 := by
  have hh := h.closed hs hw ht he
  have hg := h.sol
  rw [hh, union_empty] at hg
  exact ⟨hh,hg.need_range.2⟩

end Audit
