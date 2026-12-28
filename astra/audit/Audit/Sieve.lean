import Audit.OddPrime
import Audit.Witness
namespace Audit.Cpp
open Audit.Exec

abbrev Flags := ℕ → Bool

def Marked (k y : ℕ) := ∃ x : ℕ, x.Prime ∧ x < k ∧ x*x ≤ y ∧ x ∣ y
def Correct (L k : ℕ) (f : Flags) := ∀ y ≤ L, f y = true ↔ Marked k y

def strike (L x : ℕ) (f : Flags) : Flags := fun y =>
  f y || decide (x ≤ L/x ∧ y ≤ L ∧ x*x ≤ y ∧ x ∣ y)

/-- Values written by the inner arithmetic progression, including the endpoint. -/
theorem progression {L x y : ℕ} (hp : 0 < x) :
    (x ≤ L/x ∧ y ≤ L ∧ x*x ≤ y ∧ x ∣ y) ↔
    (∃ i : ℕ, y = x*x + i*x ∧ y ≤ L) := by
  rw [Nat.le_div_iff_mul_le hp]
  constructor
  · rintro ⟨_,h,hx,⟨m,rfl⟩⟩
    have hm := Nat.le_of_mul_le_mul_left hx hp
    refine ⟨m-x,?_,h⟩
    rw [Nat.mul_comm (m-x),← Nat.mul_add,Nat.add_sub_of_le hm]
  · rintro ⟨i,rfl,h⟩
    exact ⟨by omega,h,by omega,dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)⟩

variable {L x : ℕ} {f : Flags}

theorem unmarked (hx : 2 ≤ x) (hl : x ≤ L) (h : Correct L x f) :
    f x = false ↔ x.Prime := by
  rw [← Bool.not_eq_true,h x hl]
  constructor
  · intro hn
    by_contra hp
    have hq := Nat.minFac_prime (by omega : x ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hp
    rw [pow_two] at hs
    exact hn ⟨_,hq,lt_of_le_of_lt (Nat.le_sqrt.mpr hs) (Nat.sqrt_lt_self hx),hs,Nat.minFac_dvd x⟩
  · rintro hp ⟨p,hp',hl',_,hd⟩
    have := hp.eq_one_or_self_of_dvd p hd
    have := hp'.two_le
    omega

theorem next_strike (hp : x.Prime) (h : Correct L x f) :
    Correct L (x+1) (strike L x f) := by
  intro y hy
  simp only [strike,Bool.or_eq_true,decide_eq_true_eq,h y hy,Nat.le_div_iff_mul_le hp.pos]
  constructor
  · rintro (⟨p,hp',hl',h1,h2⟩|⟨_,_,h1,h2⟩)
    · exact ⟨p,hp',by omega,h1,h2⟩
    · exact ⟨x,hp,by omega,h1,h2⟩
  · rintro ⟨p,hp',hl',h1,h2⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl') with hl|rfl
    · exact Or.inl ⟨p,hp',hl,h1,h2⟩
    · exact Or.inr ⟨h1.trans hy,hy,h1,h2⟩

theorem next_skip (hp : ¬x.Prime) (h : Correct L x f) : Correct L (x+1) f := by
  intro y hy
  rw [h y hy]
  constructor
  · rintro ⟨p,hp',hl',h1,h2⟩
    exact ⟨p,hp',by omega,h1,h2⟩
  · rintro ⟨p,hp',hl',h1,h2⟩
    have hne : p ≠ x := fun he => hp (he ▸ hp')
    exact ⟨p,hp',by omega,h1,h2⟩

def sweepSieve (L : ℕ) : ℕ → ℕ → Flags → List ℕ
  | 0,_,_ => []
  | n+1,x,f => if f x then sweepSieve L n (x+1) f
    else x :: sweepSieve L n (x+1) (strike L x f)

theorem sweepSieve_eq {n : ℕ} (hx : 2 ≤ x) (hl : x+n ≤ L+1) (h : Correct L x f)
    (c : Array Bool) (hc : CacheOK c) :
    sweepSieve L n x f = (List.range' x n).filter (testP c) := by
  induction n generalizing x f with
  | zero => simp [sweepSieve]
  | succ n ih =>
    rw [sweepSieve,List.range'_succ,List.filter_cons]
    have hu := unmarked hx (by omega) h
    by_cases hp : x.Prime
    · simp only [hu.mpr hp,Bool.false_eq_true,if_false,(hc x).mpr hp,if_true]
      rw [ih (by omega) (by omega) (next_strike hp h)]
    · have ht : f x = true := by simpa using mt hu.mp hp
      simp only [ht,if_true,if_neg (mt (hc x).mp hp)]
      exact ih (by omega) (by omega) (next_skip hp h)

def sieve (L : ℕ) := sweepSieve L (L+1-2) 2 (fun _ => false)

theorem sieve_eq (L : ℕ) (c : Array Bool) (hc : CacheOK c) :
    sieve L = between c 2 L := by
  by_cases hL : L < 1
  · rw [show L = 0 by omega]; rfl
  refine sweepSieve_eq (by decide) (by omega) ?_ c hc
  intro y _
  simp only [Bool.false_eq_true,false_iff]
  rintro ⟨p,hp,hl,_⟩
  exact (not_lt_of_ge hp.two_le) hl

theorem mem_sieve {p L : ℕ} : p ∈ sieve L ↔ p.Prime ∧ p ≤ L := by
  rw [sieve_eq _ _ (cache_ok 0),(cache_ok 0).interval]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.two_le,h.2⟩⟩

theorem sorted_sieve (L : ℕ) : (sieve L).Pairwise (· < ·) := by
  rw [sieve_eq _ _ (cache_ok 0)]
  exact (List.pairwise_lt_range' 1).filter _

end Audit.Cpp
