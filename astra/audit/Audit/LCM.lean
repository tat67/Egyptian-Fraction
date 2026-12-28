import Audit.Words
import Audit.Witness
open Finset SemiprimeEgypt

namespace Audit.Cpp

def max64 : ℕ := 2^63-1
def max128 : ℕ := 2^127-1
def multiplier (D x : ℕ) := x / Nat.gcd x (D % x)
def accumulate : ℕ → List ℕ → ℕ
  | D,[] => D
  | D,x::xs => accumulate (Nat.lcm D x) xs

/-- The stop-on-failed-guard convention, with natural numbers for positive inputs. -/
def guardedLCM : ℕ → List ℕ → Option ℕ
  | D,[] => some D
  | D,x::xs =>
      let y := multiplier D x
      if D ≤ max128 / y then guardedLCM (D*y) xs else none

def numerator (D : ℕ) (xs : List ℕ) := (xs.map (fun x => D/x)).sum

def report (xs : List ℕ) : Option Bool := do
  if !xs.Nodup then none else
  let D ← guardedLCM 1 xs
  if D ≤ max128/48 then some (numerator D xs == D) else none

variable {xs : List ℕ} {D x y : ℕ}

theorem mul_lcm (D x : ℕ) : D * multiplier D x = Nat.lcm D x := by
  have hg : Nat.gcd x (D%x) = Nat.gcd D x := by
    rw [Nat.gcd_comm x (D%x),← Nat.gcd_rec,Nat.gcd_comm]
  rw [multiplier,hg,← Nat.mul_div_assoc D (Nat.gcd_dvd_right D x)]
  rfl

theorem multiplier_pos (hx : 0 < x) (D : ℕ) : 0 < multiplier D x := by
  have hg := Nat.gcd_dvd_left x (D%x)
  exact Nat.div_pos (Nat.le_of_dvd hx hg) (Nat.pos_of_dvd_of_pos hg hx)

theorem multiplier_word (hx : 0 < x) (hl : x ≤ max64) (D : ℕ) :
    D%x ≤ max64 ∧ multiplier D x ≤ max64 :=
  ⟨(Nat.mod_lt D hx).le.trans hl,(Nat.div_le_self x _).trans hl⟩

theorem common (hD : 0 < D) (hp : ∀ x ∈ xs, 0 < x) :
    0 < accumulate D xs ∧ D ∣ accumulate D xs ∧ ∀ x ∈ xs, x ∣ accumulate D xs := by
  induction xs generalizing D with
  | nil => exact ⟨hD,dvd_refl _,by simp⟩
  | cons x xs ih =>
    obtain ⟨hh,hd,ht⟩ := ih (Nat.lcm_pos hD (hp x List.mem_cons_self))
      (fun i hi => hp i (List.mem_cons_of_mem _ hi))
    refine ⟨hh,dvd_trans (Nat.dvd_lcm_left D x) hd,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hu
    · exact dvd_trans (Nat.dvd_lcm_right _ _) hd
    · exact ht i hu

theorem least (hd : D ∣ y) (hp : ∀ x ∈ xs, x ∣ y) : accumulate D xs ∣ y := by
  induction xs generalizing D with
  | nil => exact hd
  | cons x xs ih =>
    exact ih (Nat.lcm_dvd hd (hp _ List.mem_cons_self))
      (fun i hi => hp i (List.mem_cons_of_mem _ hi))

theorem guarded (hD : 0 < D) (hl : D ≤ max128) (hp : ∀ x ∈ xs, 0 < x) :
    guardedLCM D xs = if accumulate D xs ≤ max128 then some (accumulate D xs) else none := by
  induction xs generalizing D with
  | nil => simp [guardedLCM,accumulate,hl]
  | cons x xs ih =>
    have hx := hp x List.mem_cons_self
    have ht : ∀ i ∈ xs, 0 < i := fun i hi => hp i (List.mem_cons_of_mem _ hi)
    have hn := Nat.lcm_pos hD hx
    have he : D ≤ max128 / multiplier D x ↔ Nat.lcm D x ≤ max128 := by
      rw [Nat.le_div_iff_mul_le (multiplier_pos hx D),mul_lcm]
    rw [guardedLCM,accumulate]
    by_cases hh : Nat.lcm D x ≤ max128
    · rw [ite_eq_left (he.mpr hh),mul_lcm,ih hn hh ht]
    · have hu := common hn ht
      have hg := Nat.le_of_dvd hu.1 hu.2.1
      rw [ite_eq_right (mt he.mp hh),ite_eq_right (by omega :
        ¬ accumulate (Nat.lcm D x) xs ≤ max128)]

theorem numerator_bound (xs : List ℕ) (D : ℕ) : numerator D xs ≤ xs.length * D := by
  induction xs with
  | nil => simp [numerator]
  | cons i is ih =>
    unfold numerator at *
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm _ D]
    exact Nat.add_le_add (Nat.div_le_self _ _) ih

theorem sum_safe (hl : xs.length ≤ 48) (hd : D ≤ max128/48) :
    numerator D xs ≤ max128 := by
  apply (numerator_bound xs D).trans
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left D hl).trans ((Nat.le_div_iff_mul_le (by decide : 0<48)).mp hd)

theorem report_exact (hn : xs.Nodup) (hp : ∀ d ∈ xs, 0 < d) :
    report xs = if accumulate 1 xs ≤ max128/48
      then some (decide (recipSum xs.toFinset = 1)) else none := by
  have hc := common (by decide : 0 < 1) hp
  have he : recipSum xs.toFinset = 1 ↔ numerator (accumulate 1 xs) xs = accumulate 1 xs := by
    rw [Data.exact_sum (fun i hi => hp i (List.mem_toFinset.mp hi)) hc.1
      (fun i hi => Nat.dvd_iff_mod_eq_zero.mp (hc.2.2 i (List.mem_toFinset.mp hi))),
      List.sum_toFinset _ hn]
    rfl
  simp only [report,hn,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,
    guarded (by decide : 0 < 1) (by decide) hp]
  by_cases hh : accumulate 1 xs ≤ max128
  · have ht : ∀ m n : ℕ, (m == n) = decide (m = n) :=
      fun m n => Bool.eq_iff_iff.mpr (by simp)
    simp [hh,he,ht]
  · have hv := Nat.div_le_self max128 48
    simp [hh,show ¬ accumulate 1 xs ≤ max128/48 by omega]

theorem report_passes (hn : xs.Nodup) (hp : ∀ d ∈ xs, 0 < d)
    (hD : 0 < D) (hd : ∀ d ∈ xs, d ∣ D) (hl : D ≤ max128/48) :
    report xs = some (decide (recipSum xs.toFinset = 1)) := by
  have he := Nat.le_of_dvd hD (least (one_dvd _) hd)
  rw [report_exact hn hp,ite_eq_left (he.trans hl)]

end Audit.Cpp
