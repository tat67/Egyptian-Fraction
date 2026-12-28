import Audit.DP

open Finset SemiprimeEgypt
namespace Audit

def primes (t : ℕ) : Finset ℕ := (range t).filter Nat.Prime
@[simp] theorem mem_primes {p t : ℕ} : p ∈ primes t ↔ p.Prime ∧ p < t := by
  simp [primes, and_comm]

/-- The optional core edges still open are the denominators in F.
Any edge beyond the current frontier is allowed at this relaxation. -/
def OpenAt (t : ℕ) (F W : Finset ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < t → q < t → p*q ∈ W → p*q ∈ F

def Sealed (P W : Finset ℕ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p*q ∉ W

def share (t : ℕ) (a : ℤ) (w : ℕ → ℕ → ℤ) (p q : ℕ) :=
  if q < t then w p q else score a (p*q)

structure Plan (t : ℕ) (F : Finset ℕ) where
  a : ℤ
  w : ℕ → ℕ → ℤ
  f : ℕ → ℕ → ℤ
  positive : 0 ≤ a
  cutoff : (upper (t*t) : ℤ) ≤ a
  split : ∀ p ∈ primes t, ∀ q ∈ primes t, p < q → p*q ∈ F →
    w p q + w q p = score a (p*q)
  row : ∀ p ∈ primes t,
    Pot p (fun q => q.Prime ∧ q ≠ p ∧ (p*q ∈ F ∨ t ≤ q)) (share t a w p) (f p)

def credit {t : ℕ} {F : Finset ℕ} (b : Plan t F) (S : Finset ℕ) :=
  b.a * (48 - (S.card : ℤ)) - need S + ∑ p ∈ primes t, b.f p (due S p).val

variable {t : ℕ} {F S W : Finset ℕ}
theorem Plan.pay (b : Plan t F) (ht : 0 < t)
    (hw : OpenAt t F W) (hl : Legal W) (d : ℕ) (hd : d ∈ W) :
    score b.a d ≤ ∑ p ∈ primes t, if p ∣ d then share t b.a b.w p (d/p) else 0 := by
  obtain ⟨p,q,hp,hq,hlt,rfl⟩ := hl _ hd
  rw [charge_pair (w := share t b.a b.w) (fun _ h => (mem_primes.mp h).1) hp hq hlt.ne]
  simp only [mem_primes, hp, hq, true_and]
  by_cases h : q < t
  · have h1 := hlt.trans h
    have h2 := b.split p (mem_primes.mpr ⟨hp,h1⟩) q (mem_primes.mpr ⟨hq,h⟩) hlt
      (hw p q hp hq h1 h hd)
    simp [share,h,h1,h2]
  by_cases h1 : p < t
  · simp [share,h,h1]
  have hv := upper_anti (Nat.mul_pos ht ht) (Nat.mul_le_mul (le_of_not_gt h1) (le_of_not_gt h))
  have hc := b.cutoff
  simp [h,h1,score]
  omega

/-- A completed solution survives every admissible price and weight split.
This is the common core/tail early-exit theorem. -/
theorem Plan.sound (b : Plan t F) (ht : 0 < t) (h : Ext S W) (hw : OpenAt t F W) :
    0 ≤ credit b S := by
  have hc := sum_le_sum (s := W) (b.pay ht hw h.right)
  rw [← charge_sum W (primes t) (share t b.a b.w)] at hc
  have hd : ∑ p ∈ primes t, ∑ q ∈ nbr W p, share t b.a b.w p q ≤
      ∑ p ∈ primes t, b.f p (due S p).val := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hpr,hpt⟩ := mem_primes.mp hp
    apply (b.row p hp).row hpr h
    intro q hq
    obtain ⟨hqr,hne⟩ := h.right.nbr hpr hq
    exact ⟨hqr,hne,or_iff_not_imp_right.mpr (fun n =>
      hw p q hpr hqr hpt (lt_of_not_ge n) ((mem_nbr hpr.pos).mp hq))⟩
  unfold credit
  have hh := h.slack b.positive
  omega

theorem Plan.prune (b : Plan t F) (ht : 0 < t) (hv : credit b S < 0) :
    ¬ ∃ W, Ext S W ∧ OpenAt t F W := by
  rintro ⟨W,h,hw⟩
  exact (b.sound ht h hw).not_gt hv

theorem OpenAt.skip {d : ℕ} (hw : OpenAt t F W) (hd : d ∉ W) : OpenAt t (F.erase d) W := by
  intro p q hp hq pt qt h
  exact mem_erase.mpr ⟨fun e => hd (e ▸ h),hw p q hp hq pt qt h⟩

theorem OpenAt.take {d : ℕ} (hw : OpenAt t F W) : OpenAt t (F.erase d) (W.erase d) := by
  intro p q hp hq pt qt h
  obtain ⟨hne,hm⟩ := mem_erase.mp h
  exact mem_erase.mpr ⟨hne,hw p q hp hq pt qt hm⟩

/-- An edge whose two prices sum to its score still does so after all balancing passes. -/
def move (u v yes no : ℤ) : ℤ × ℤ :=
  let s := (yes-no).tdiv 2
  if |u-s| ≤ U ∧ |v+s| ≤ U then (u-s,v+s) else (u,v)

theorem move_sum (u v yes no : ℤ) : (move u v yes no).1 + (move u v yes no).2 = u+v := by
  unfold move
  dsimp
  split <;> simp

theorem move_bound {u v : ℤ} (hu : |u| ≤ U) (hv : |v| ≤ U) (yes no : ℤ) :
    |(move u v yes no).1| ≤ U ∧ |(move u v yes no).2| ≤ U := by
  unfold move
  dsimp
  split
  · assumption
  · exact ⟨hu,hv⟩

def passes (w : ℤ × ℤ) : List (ℤ × ℤ) → ℤ × ℤ
  | [] => w
  | h::s => passes (move w.1 w.2 h.1 h.2) s

theorem passes_sum (w : ℤ × ℤ) (s : List (ℤ × ℤ)) : (passes w s).1 + (passes w s).2 = w.1+w.2 := by
  induction s generalizing w with
  | nil => rfl
  | cons x xs ih => rw [passes, ih, move_sum]

theorem balanced (z : ℤ) (s : List (ℤ × ℤ)) :
    let v := passes (z.tdiv 2,z-z.tdiv 2) s
    v.1 + v.2 = z := by
  dsimp only
  rw [passes_sum]
  simp

end Audit
