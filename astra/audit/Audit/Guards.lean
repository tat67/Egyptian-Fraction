import Audit.LCM
open Finset SemiprimeEgypt
namespace Audit.Cpp

variable {p q D i j s f u v m n r t : ℕ}

theorem product_guard (hp : 0 < p) (hd : D ≤ max128/64/p) :
    D*p ≤ max128/64 := (Nat.le_div_iff_mul_le hp).mp hd

theorem shift_guard (h : n < 30) :
    n < 32 ∧ 2^n < 2^32 ∧ 2^n-1 < 2^32 ∧ n < 48 := by
  have hh : 2^n < (2:ℕ)^32 := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

theorem star_weight (hD : 0 < D) (hp : 0 < p) (hd : p ∣ D) (hr : r < p) :
    D/p ≤ D ∧ (D/p)*r < D := by
  have hh : 0 < D/p := by
    exact Nat.div_pos (Nat.le_of_dvd hD hd) hp
  exact ⟨Nat.div_le_self _ _,(Nat.mul_lt_mul_of_pos_left hr hh).trans_eq
    (Nat.div_mul_cancel hd)⟩

theorem frac_once (hf : f < D) (hu : u < D) :
    (if D ≤ f+u then f+u-D else f+u) = (f+u)%D := by
  split
  · next hh =>
    rw [Nat.mod_eq_sub_mod hh,Nat.mod_eq_of_lt (by omega : f+u-D < D)]
  · next hh => exact (Nat.mod_eq_of_lt (by omega : f+u < D)).symm

theorem extend_guard (hd : D ≤ max128/64) (hf : f < D) (hu : u < D)
    (hs : s ≤ n*D) (hv : v ≤ D) (hn : n < 30) :
    f+u ≤ max128 ∧ (if D ≤ f+u then f+u-D else f+u) < D ∧
    s+v ≤ (n+1)*D ∧ s+v ≤ max128 := by
  have hh := Nat.mul_le_mul_right D (show n ≤ 29 by omega)
  rw [frac_once hf hu,add_mul,one_mul]
  refine ⟨?_,Nat.mod_lt _ (by omega),by omega,?_⟩ <;> unfold max128 at * <;> omega

theorem block_guard (hn : n < 30) (hm : m+n = 48) (hi : i < n) :
    i < 48 ∧ m < 48 ∧ m+i < 48 ∧ m+(i+1) ≤ 48 := by omega

theorem center_guard (hp : 0 < p) (hg : q ≤ max64/p) (hv : v ≤ 1000000) :
    q ≤ max64 ∧ q*p ≤ max64 ∧ q*v ≤ max128 := by
  have hq := hg.trans (Nat.div_le_self _ _)
  exact ⟨hq,(Nat.le_div_iff_mul_le hp).mp hg,(Nat.mul_le_mul hq hv).trans (by decide)⟩

theorem center_residue (hp : 0 < p) (hb : p ≤ 1000000) (hr : r < p) (q : ℕ) :
    (q%p)*r ≤ max128 ∧ (q%p)*r%p = q*r%p :=
  ⟨(Nat.mul_le_mul ((Nat.mod_lt q hp).le.trans hb) (hr.le.trans hb)).trans (by decide),
    Nat.mod_mul_mod q r p⟩

theorem divisor_word (hp : p ≤ max64) (hv : 0 < v) (hg : v ≤ p/v) :
    v*v ≤ p ∧ v+2 ≤ max64 := by
  have hs := (Nat.le_div_iff_mul_le hv).mp hg
  have hv' : v < 2^32 := by
    by_contra! h
    have hh := (Nat.mul_le_mul h h).trans (hs.trans hp)
    exact (by decide : ¬(2:ℕ)^32*2^32 ≤ max64) hh
  exact ⟨hs,by norm_num [max64] at *; omega⟩

theorem sieve_ops (hx : 2 ≤ p) (hg : p ≤ 1000000/p) (hy : i ≤ 1000000) :
    p*p ≤ 1000000 ∧ Exec.fits 32 (p*p) ∧ Exec.fits 32 (i+p) := by
  have hn : 0 < p := by omega
  have hs := (Nat.le_div_iff_mul_le hn).mp hg
  have hh := Nat.div_le_self 1000000 p
  refine ⟨hs,?_,?_⟩ <;> norm_num [Exec.fits] <;> omega

theorem table_indices (hn : n ≤ 22) (hj : j < n) (hr : r < p) (hp : p < 83) :
    j < 22 ∧ j+1 < 23 ∧ n < 23 ∧ r < 83 ∧ j < 96 ∧ n < 96 := by omega

theorem tail_indices (hj : j < 95) (hi : i < j) (hk : m < 9) :
    i < 96 ∧ j < 96 ∧ j+1 < 96 ∧ m < 9 := by omega

theorem restore_count
    (hn : u ≠ 0 → 0 < n) :
    let newK := n + Exec.flag v - Exec.flag u
    newK + Exec.flag u = n + Exec.flag v ∧ newK ≤ n+1 ∧
    (m+1+newK ≤ 48 → m < 48) := by
  simp only [Exec.flag]
  split_ifs <;> omega

end Audit.Cpp
