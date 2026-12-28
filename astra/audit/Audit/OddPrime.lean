import Audit.Lists
import Audit.Guards
open Finset SemiprimeEgypt
namespace Audit.Cpp

/-- The C++ trial loop uses division for the loop guard. -/
def oddLoop (p : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | k+1,d =>
    if d ≤ p/d then
      if p%d = 0 then false else oddLoop p k (d+2)
    else true

def isPrime (p : ℕ) :=
  if p < 2 ∨ p%2 = 0 then decide (p = 2) else oddLoop p p 3

variable {p d k : ℕ}

theorem square_stop (hd : 0 < d) :
    d ≤ p/d ↔ d ≤ p.sqrt := by rw [Nat.le_div_iff_mul_le hd,Nat.le_sqrt]

theorem odd_correct (hp : 2 ≤ p) (hn : p%2 ≠ 0) (hd : 3 ≤ d) (ho : d%2=1)
    (hk : p < d+k) (hx : ∀ i, 2 ≤ i → i < d → ¬ i ∣ p) :
    oddLoop p k d = true ↔ p.Prime := by
  induction k generalizing d with
  | zero =>
    have hh := Nat.sqrt_lt_self hp
    exact iff_of_true rfl (Nat.prime_def_le_sqrt.mpr ⟨hp,fun i hi hm => hx i hi (by omega)⟩)
  | succ k ih =>
    rw [oddLoop]
    split
    · next h =>
      have hl := (square_stop (by omega : 0 < d)).mp h
      split
      · next he =>
        have hn' : ¬ p.Prime := fun hpr =>
          (Nat.prime_def_le_sqrt.mp hpr).2 d (by omega) hl (Nat.dvd_of_mod_eq_zero he)
        simp [hn']
      · next he =>
        apply ih (by omega) (by omega) (by omega)
        intro i hi ht hm
        rcases lt_trichotomy i d with hv|rfl|hv
        · exact hx _ hi hv hm
        · exact he (Nat.dvd_iff_mod_eq_zero.mp hm)
        · have hv' : 2 ∣ i := Nat.dvd_of_mod_eq_zero (by omega)
          exact hn (Nat.dvd_iff_mod_eq_zero.mp (dvd_trans hv' hm))
    · next h =>
      have hl := mt (square_stop (by omega : 0 < d)).mpr h
      exact iff_of_true rfl (Nat.prime_def_le_sqrt.mpr ⟨hp,fun i hi hm => hx i hi (by omega)⟩)

theorem isPrime_iff (p : ℕ) : isPrime p = true ↔ p.Prime := by
  rw [isPrime]
  split
  · next h =>
    rw [decide_eq_true_eq]
    refine ⟨fun he => he.symm ▸ Nat.prime_two,fun hp => ?_⟩
    have hh := hp.two_le
    have he : p % 2 = 0 := by omega
    have hm := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero he)
    omega
  · next h =>
    apply odd_correct (by omega) (by omega) (by decide) (by decide) (by omega)
    intro i hi hl hm
    have he := Nat.dvd_iff_mod_eq_zero.mp hm
    rw [show i = 2 by omega] at he
    omega

theorem prime_cache_agrees (n p : ℕ) :
    isPrime p = Exec.testP (Exec.primeCache n) p :=
  Bool.eq_iff_iff.mpr ((isPrime_iff p).trans ((Exec.cache_ok n) p).symm)

end Audit.Cpp
