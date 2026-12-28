import SemiprimeEgypt.Basic

open Finset SemiprimeEgypt
namespace Audit

def Target (T : Finset ℕ) : Prop :=
  (∀ d ∈ T, IsSP d) ∧ T.card ≤ 48 ∧ recipSum T = 1

theorem Target.localCond {T : Finset ℕ} (h : Target T) : LocalCond T :=
  (integral_iff_localCond T h.1).mp ⟨1, by simpa using h.2.2⟩

def U : ℕ := 10000000000000000
def upper (d : ℕ) : ℕ := U / d + 1
def need (T : Finset ℕ) : ℤ := (U : ℤ) - ∑ d ∈ T, (upper d : ℤ)

theorem upper_mul {d : ℕ} (hd : 0 < d) :
    U < upper d * d ∧ upper d * d ≤ U + d := by
  unfold upper
  rw [add_mul, one_mul]
  have h := Nat.mod_lt U hd
  have e := Nat.mod_add_div U d
  rw [Nat.mul_comm d] at e
  omega

theorem split_keep (x y shift : ℤ) : x - shift + (y + shift) = x + y := by omega

theorem pick_guard (slack rest no yes : ℤ)
    (h : rest = slack - max no yes) :
    rest + no ≤ slack ∧ rest + yes ≤ slack := by omega

theorem spare_nonneg (count k : ℕ) (h : count + k ≤ 48) :
    count + k + (48 - count - k) = 48 := by omega

end Audit
