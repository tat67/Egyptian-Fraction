import Audit.Balancer
open Finset SemiprimeEgypt
namespace Audit.Exec

structure Square (n : ℕ) (m : Sheet) : Prop where
  size : m.size = n
  row : ∀ i, i < n → (lookup m i).size = n

structure Balanced (n : ℕ) (a : ℤ) (m : Sheet) : Prop extends Square n m where
  bound : ∀ p q, p < n → q < n → |atW m p q| ≤ (U:ℤ)
  sum : ∀ p q, p < n → q < n → p ≠ q → atW m p q + atW m q p = score a (p*q)
  diag : ∀ p, p < n → atW m p p = 0

variable {n p q i j : ℕ} {a : ℤ} {m : Sheet}

theorem Square.write (h : Square n m) (p q : ℕ) (v : ℤ) : Square n (writeW m p q v) := by
  refine ⟨by simp [writeW,h.size],?_⟩
  intro i hi
  rw [writeW,lookup,read_set _ _ (by rw [h.size]; exact hi)]
  change (if p=i then (lookup m p).setIfInBounds q v else lookup m i).size = n
  split
  · next e => subst p; rw [Array.size_setIfInBounds,h.row i hi]
  · exact h.row i hi

theorem Square.at_write (h : Square n m) (hi : i < n) (hj : j < n) (p q : ℕ) (v : ℤ) :
    atW (writeW m p q v) i j = if p=i ∧ q=j then v else atW m i j := by
  rw [atW,writeW,lookup,read_set _ _ (by rw [h.size]; exact hi)]
  by_cases he : p=i
  · subst p
    rw [ite_eq_left rfl,fetch,read_set _ _ (by rw [h.row i hi]; exact hj)]
    simp only [true_and]
    rfl
  · rw [ite_eq_right he,ite_eq_right (not_and_of_not_left _ he)]
    rfl

theorem bounded_score (ha : 0 < a) (hb : a ≤ (U:ℤ)) (d : ℕ) : |score a d| ≤ (U:ℤ) := by
  have ht : upper d ≤ U + 1 := Nat.add_le_add_right (Nat.div_le_self U d) 1
  rw [score,abs_le]
  omega

theorem halves {x : ℤ} (h : |x| ≤ (U:ℤ)) :
    |x.tdiv 2| ≤ (U:ℤ) ∧ |x-x.tdiv 2| ≤ (U:ℤ) := by
  rw [abs_le] at h
  rw [abs_le,abs_le]
  by_cases ht : 0 ≤ x
  · have h1 := Int.tdiv_nonneg ht (by decide : (0:ℤ) ≤ 2)
    have h2 := Int.tdiv_le_self 2 ht
    omega
  · have h1 := Int.tdiv_nonneg (by omega : 0 ≤ -x) (by decide : (0:ℤ) ≤ 2)
    have h2 := Int.tdiv_le_self 2 (by omega : 0 ≤ -x)
    rw [Int.neg_tdiv] at h1 h2
    omega

theorem at_init (hp : p < n) (hq : q < n) (a : ℤ) :
    atW (initialWeights n a) p q = half a p q := by
  rw [atW,lookup,initialWeights,read_tab _ _ hp,fetch,read_tab _ _ hq]

theorem initial_balanced (ha : 0 < a) (hb : a ≤ (U:ℤ)) (n : ℕ) :
    Balanced n a (initialWeights n a) := by
  refine ⟨⟨by simp [initialWeights],?_⟩,?_,?_,?_⟩
  · intro i hi
    rw [lookup,initialWeights,read_tab _ _ hi,Array.size_ofFn]
  · intro p q hp hq
    rw [at_init hp hq,half]
    have hh := halves (bounded_score ha hb (p*q))
    split
    · exact hh.1
    · split
      · exact hh.2
      · simp
  · intro p q hp hq hn
    rw [at_init hp hq,at_init hq hp]
    rcases lt_or_gt_of_ne hn with h|h <;>
      simp [half,h,h.not_gt,Nat.mul_comm q p]
  · intro p hp
    rw [at_init hp hp]
    simp [half]

theorem Square.at_transfer (h : Square n m) (hi : i < n) (hj : j < n) (p q : ℕ)
    (yes no : ℤ) :
    let v := move (atW m p q) (atW m q p) yes no
    atW (transfer m p q yes no) i j =
      if q=i ∧ p=j then v.2 else if p=i ∧ q=j then v.1 else atW m i j := by
  dsimp only [transfer]
  rw [(h.write _ _ _).at_write hi hj,h.at_write hi hj]

theorem Balanced.transfer (h : Balanced n a m) (hp : p < n) (hq : q < n) (hn : p ≠ q)
    (yes no : ℤ) : Balanced n a (Exec.transfer m p q yes no) := by
  have hh := move_bound (h.bound p q hp hq) (h.bound q p hq hp) yes no
  have he := move_sum (atW m p q) (atW m q p) yes no
  refine ⟨(h.toSquare.write _ _ _).write _ _ _,?_,?_,?_⟩
  · intro i j hi hj
    rw [h.at_transfer hi hj]
    split
    · exact hh.2
    split
    · exact hh.1
    exact h.bound _ _ hi hj
  · intro i j hi hj hij
    rw [h.at_transfer hi hj,h.at_transfer hj hi]
    by_cases h1 : q=i ∧ p=j
    · obtain ⟨rfl,rfl⟩ := h1
      simp only [hn,hn.symm,and_self,ite_true,ite_false]
      rw [add_comm,he,h.sum _ _ hp hq hn,Nat.mul_comm]
    by_cases h2 : p=i ∧ q=j
    · obtain ⟨rfl,rfl⟩ := h2
      simp only [hn,hn.symm,and_self,ite_true,ite_false]
      rw [he,h.sum _ _ hp hq hn]
    rw [ite_eq_right h1,ite_eq_right h2,ite_eq_right (mt And.symm h2),
      ite_eq_right (mt And.symm h1),h.sum _ _ hi hj hij]
  · intro i hi
    rw [h.at_transfer hi hi,ite_eq_right (fun he => hn (he.2.trans he.1.symm)),
      ite_eq_right (fun he => hn (he.1.trans he.2.symm)),h.diag i hi]

end Audit.Exec
