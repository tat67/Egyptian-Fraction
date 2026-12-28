import Audit.OddPrime
open Finset SemiprimeEgypt
namespace Audit.Cpp

def Alternates (u v : ℤ) := (0 ≤ u ∧ v ≤ 0) ∨ (u ≤ 0 ∧ 0 ≤ v)

/-- x is the first input to inverse, m the modulus. -/
structure Euclid (x m a b : ℕ) (u v : ℤ) : Prop where
  gcd : Nat.gcd a b = 1
  lhs : (u : ZMod m) * x = (a : ZMod m)
  rhs : (v : ZMod m) * x = (b : ZMod m)
  signs : Alternates u v
  size : |u| * b + |v| * a = (m:ℤ)
  left : |u| ≤ (m:ℤ)
  right : |v| ≤ (m:ℤ)

variable {x m a b k : ℕ} {u v : ℤ}

theorem start_euclid (hx : x.Prime) (hm : m.Prime) (hn : x ≠ m) :
    Euclid x m x m 1 0 := by
  have := hm.pos
  refine ⟨(Nat.coprime_primes hx hm).mpr hn,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Alternates] <;> omega

theorem alternate (ho : Alternates u v) (q : ℕ) :
    Alternates v (u-(q:ℤ)*v) ∧ |u-(q:ℤ)*v| = |u|+(q:ℤ)*|v| := by
  have hq := Int.natCast_nonneg q
  rcases ho with ⟨hu,hv⟩|⟨hu,hv⟩
  · have hm := mul_nonpos_of_nonneg_of_nonpos hq hv
    have hh : 0 ≤ u - (q:ℤ)*v := by omega
    refine ⟨Or.inr ⟨hv,hh⟩,?_⟩
    rw [abs_of_nonneg hh,abs_of_nonneg hu,abs_of_nonpos hv,mul_neg,sub_eq_add_neg]
  · have hm := mul_nonneg hq hv
    have hh : u - (q:ℤ)*v ≤ 0 := by omega
    refine ⟨Or.inl ⟨hv,hh⟩,?_⟩
    rw [abs_of_nonpos hh,abs_of_nonpos hu,abs_of_nonneg hv]
    omega

theorem rem_sub (a b : ℕ) :
    a%b + (a/b)*b = a := by rw [mul_comm (a/b)]; exact Nat.mod_add_div _ _

theorem Euclid.step (h : Euclid x m a b u v) (hb : 0 < b) :
    Euclid x m b (a%b) v (u-(a/b:ℕ)*v) := by
  obtain ⟨hs,he⟩ := alternate h.signs (a/b)
  have hi : |v| * ((a%b:ℕ):ℤ) + |u-(a/b:ℕ)*v| * (b:ℤ) = (m:ℤ) := by
    rw [he,← h.size]
    have hz : ((a%b:ℕ):ℤ) + ((a/b:ℕ):ℤ)*b = (a:ℤ) := by exact_mod_cast rem_sub a b
    calc
      _ = |u| * b + |v| * (((a%b:ℕ):ℤ) + ((a/b:ℕ):ℤ)*b) := by ring
      _ = _ := by rw [hz]
  refine ⟨?_,h.rhs,?_,hs,hi,h.right,?_⟩
  · rw [← h.gcd,Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm (a%b) b]
  · rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_mul,h.lhs,mul_assoc,h.rhs]
    have hz := congrArg (fun n : ℕ => (n : ZMod m)) (rem_sub a b)
    simp only [Nat.cast_add,Nat.cast_mul] at hz
    exact sub_eq_of_eq_add hz.symm
  · have hl := mul_nonneg (abs_nonneg v) (Int.natCast_nonneg (a%b))
    have hh : |u-(a/b:ℕ)*v| * 1 ≤ |u-(a/b:ℕ)*v| * (b:ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (abs_nonneg _)
    rw [mul_one] at hh
    omega

/-- C++ uses truncated remainders in both operations. -/
def normalized (m : ℕ) (u : ℤ) := ((u.tmod m + m).tmod m).toNat

theorem normalize_eq (hm : 0 < m) (u : ℤ) : normalized m u = (u % m).toNat := by
  have hp : (0:ℤ) < m := by omega
  have hu := Int.emod_nonneg u hp.ne'
  have hx := Int.emod_lt_of_pos u hp
  have hn : 0 ≤ u.tmod m + m := by
    rw [Int.tmod_eq_emod]
    split <;> simp only [Int.natAbs_natCast,Int.natCast_zero] <;> omega
  rw [normalized,Int.tmod_eq_emod (a := u.tmod m + m),ite_eq_left (Or.inl hn)]
  simp only [Int.natCast_zero,sub_zero,Int.tmod_eq_emod]
  split <;> simp

def euclidLoop : ℕ → ℕ → ℕ → ℤ → ℤ → Option ℤ
  | 0,_,_,_,_ => none
  | k+1,a,b,u,v =>
    if b=0 then (if a=1 then some u else none) else
      euclidLoop k b (a%b) v (u-(a/b:ℕ)*v)

theorem Euclid.done (h : Euclid x m a b u v) (hk : b < k) :
    ∃ w, euclidLoop k a b u v = some w ∧ (w : ZMod m) * x = 1 ∧ |w| ≤ (m:ℤ) := by
  induction k generalizing a b u v with
  | zero => omega
  | succ k ih =>
    rw [euclidLoop]
    by_cases hb : b = 0
    · subst b
      have ha : a = 1 := by simpa using h.gcd
      exact ⟨u,by simp [ha],by rw [h.lhs,ha,Nat.cast_one],h.left⟩
    · rw [ite_eq_right hb]
      have hh : 0 < b := by omega
      exact ih (h.step hh) ((Nat.mod_lt _ hh).trans_le (by omega))

def inverse (x m : ℕ) : Option ℕ :=
  (euclidLoop (m+1) x m 1 0).map (normalized m)

theorem inverse_eq (hx : x.Prime) (hm : m.Prime) (hn : x ≠ m) :
    inverse x m = some (Exec.inv m x) := by
  have : Fact m.Prime := ⟨hm⟩
  obtain ⟨w,hw,he,_⟩ := (start_euclid hx hm hn).done (Nat.lt_succ_self m)
  have hi := inv_eq_of_mul_eq_one_left he
  rw [inverse,hw,Option.map_some,normalize_eq hm.pos,Exec.inv,hi,← ZMod.val_intCast,Int.toNat_natCast]

theorem Euclid.arithmetic (h : Euclid x m a b u v) (hb : 0 < b)
    (ha : a ≤ 1000000) (hm : m ≤ 1000000) :
    (a/b)*b ≤ a ∧ a-(a/b)*b = a%b ∧ Exec.fits 32 ((a/b)*b) ∧
    Exec.Signed 64 (((a/b:ℕ):ℤ)*v) ∧ Exec.Signed 64 (u-(a/b:ℕ)*v) := by
  have ht := Nat.div_mul_le_self a b
  have hh := rem_sub a b
  have hn := abs_le.mp h.left
  have hs := abs_le.mp (h.step hb).right
  unfold Exec.Signed Exec.fits
  norm_num only [Nat.reduceSub,Nat.reducePow,Int.reducePow]
  exact ⟨ht,by omega,by omega,by omega,by omega⟩

end Audit.Cpp
