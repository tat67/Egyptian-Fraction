import Audit.Mass

open Finset SemiprimeEgypt
namespace Audit

def nbr (W : Finset ℕ) (p : ℕ) := (W.filter (p ∣ ·)).image (· / p)
def total (p : ℕ) (N : Finset ℕ) : ZMod p := ∑ q ∈ N, (q : ZMod p)⁻¹
def due (S : Finset ℕ) (p : ℕ) := -resid S p
def live (S : Finset ℕ) (P : Finset ℕ) := P.filter fun p => due S p ≠ 0

variable {p q d : ℕ} {S W : Finset ℕ}
theorem mem_nbr (hp : 0 < p) : q ∈ nbr W p ↔ p*q ∈ W := by
  constructor
  · intro hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨hd,hdiv⟩ := mem_filter.mp hd
    rwa [Nat.mul_div_cancel' hdiv]
  · exact fun hm => mem_image.mpr
      ⟨p*q,mem_filter.mpr ⟨hm,dvd_mul_right _ _⟩,Nat.mul_div_cancel_left q hp⟩

theorem Legal.nbr (h : Legal W) (hp : p.Prime) (hm : q ∈ Audit.nbr W p) :
    q.Prime ∧ q ≠ p := by
  have hs := h _ ((mem_nbr hp.pos).mp hm)
  have hc := hs.cofactor hp (dvd_mul_right _ _)
  rw [Nat.mul_div_cancel_left q hp.pos] at hc
  exact ⟨hc.1,hc.2.1⟩

theorem sum_nbr {R : Type} [AddCommMonoid R] (W : Finset ℕ) (p : ℕ) (w : ℕ → R) :
    ∑ q ∈ nbr W p, w q = ∑ d ∈ W, if p ∣ d then w (d/p) else 0 := by
  rw [← sum_filter, nbr, sum_image]
  intro a ha b hb he
  have h1 := Nat.div_mul_cancel (mem_filter.mp ha).2
  have h2 := Nat.div_mul_cancel (mem_filter.mp hb).2
  exact h1.symm.trans ((congrArg (· * p) he).trans h2)

theorem total_nbr (W : Finset ℕ) (p : ℕ) : total p (nbr W p) = resid W p := by
  rw [total, sum_nbr, resid, sum_filter]

theorem resid_union (h : Disjoint S W) (p : ℕ) :
    resid (S ∪ W) p = resid S p + resid W p := by
  simp only [resid, sum_filter, sum_union h]

theorem Ext.demand (h : Ext S W) (hp : p.Prime) : total p (nbr W p) = due S p := by
  rw [due, total_nbr, eq_neg_iff_add_eq_zero, add_comm, ← resid_union h.apart]
  exact h.sol.localCond p hp

theorem due_insert (hd : d ∉ S) (p : ℕ) : due (insert d S) p =
    due S p - if p ∣ d then (((d / p : ℕ) : ZMod p))⁻¹ else 0 := by
  simp only [due, resid, sum_filter, sum_insert hd]
  rw [neg_add_rev, sub_eq_add_neg]

theorem due_take_left (hp : 0 < p) (h : p*q ∉ S) :
    due (insert (p*q) S) p = due S p - (q : ZMod p)⁻¹ := by
  rw [due_insert h, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left q hp]

theorem due_take_right (hq : 0 < q) (h : p*q ∉ S) :
    due (insert (p*q) S) q = due S q - (p : ZMod q)⁻¹ := by
  rw [due_insert h, ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel p hq]

theorem due_take_other {r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h1 : r ≠ p) (h2 : r ≠ q) (h : p*q ∉ S) :
    due (insert (p*q) S) r = due S r := by
  have hn : ¬ r ∣ p*q := fun hd => (prime_dvd_sp hp hq hr hd).elim h1 h2
  rw [due_insert h, ite_eq_right hn, sub_zero]

theorem cast_ne (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) : (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hq]
  exact hne.symm

theorem inv_ne (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) : (q : ZMod p)⁻¹ ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  exact inv_ne_zero (cast_ne hp hq hne)

theorem Ext.nonempty (h : Ext S W) (hp : p.Prime) (hr : due S p ≠ 0) :
    (nbr W p).Nonempty := by
  by_contra hh
  rw [← h.demand hp, total, not_nonempty_iff_eq_empty.mp hh, sum_empty] at hr
  contradiction

theorem Ext.zero_two (h : Ext S W) (hp : p.Prime) (hr : due S p = 0)
    (hn : (nbr W p).Nonempty) : 2 ≤ (nbr W p).card := by
  by_contra hlt
  have hc := card_pos.mpr hn
  obtain ⟨q,hq⟩ := card_eq_one.mp (show (nbr W p).card = 1 by omega)
  have ⟨hqp,hne⟩ := h.right.nbr hp (show q ∈ nbr W p by simp [hq])
  have hh := h.demand hp
  rw [hq, total, sum_singleton, hr] at hh
  exact inv_ne hp hqp hne hh

theorem idx_sub (hp : p.Prime) (r : ZMod p) {v : ℕ}
    (hv : v < p) (he : q*v%p = 1) :
    (r - (q : ZMod p)⁻¹).val = (r.val + p - v) % p := by
  have : Fact p.Prime := ⟨hp⟩
  have hi : (q : ZMod p)⁻¹ = v := by
    apply inv_eq_of_mul_eq_one_right
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, he, Nat.cast_one]
  rw [hi, ← ZMod.val_natCast, Nat.cast_sub (by omega : v ≤ r.val+p),
    Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]

theorem charge_pair {w : ℕ → ℕ → ℤ} {P : Finset ℕ}
    (hall : ∀ r ∈ P, Nat.Prime r) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (∑ r ∈ P, if r ∣ p*q then w r (p*q/r) else 0) =
    (if p ∈ P then w p q else 0) + (if q ∈ P then w q p else 0) := by
  have e : ∀ r ∈ P, (if r ∣ p*q then w r (p*q/r) else 0) =
      (if p = r then w p q else 0) + (if q = r then w q p else 0) := by
    intro r hr
    by_cases a : r = p
    · subst r
      simp [dvd_mul_right, Nat.mul_div_cancel_left _ hp.pos, hne.symm]
    by_cases b : r = q
    · subst r
      simp [dvd_mul_left, Nat.mul_div_cancel _ hq.pos, hne]
    have hn : ¬ r ∣ p*q := fun hd => (prime_dvd_sp hp hq (hall r hr) hd).elim a b
    simp [hn,Ne.symm a,Ne.symm b]
  rw [sum_congr rfl e, sum_add_distrib]
  simp

theorem charge_sum (W P : Finset ℕ) (w : ℕ → ℕ → ℤ) :
    ∑ p ∈ P, ∑ q ∈ nbr W p, w p q =
    ∑ d ∈ W, ∑ r ∈ P, if r ∣ d then w r (d/r) else 0 := by
  simp_rw [sum_nbr]
  rw [sum_comm]
end Audit
