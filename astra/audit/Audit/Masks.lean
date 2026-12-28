import Audit.Bitmap
import Audit.Lists
namespace Audit.Cpp
open Bitmap Exec

def clearLow (m : ℕ) := m &&& (m-1)

/-- The repeated C++ update a &= a-1 removes exactly the least set bit. -/
theorem clear_bit (i m : ℕ) :
    (clearLow m).testBit i = true ↔
      m.testBit i = true ∧ ∃ j < i, m.testBit j = true := by
  simp only [clearLow,Nat.testBit_and,Bool.and_eq_true]
  induction i generalizing m with
  | zero =>
    simp only [Nat.testBit_zero,decide_eq_true_eq]
    omega
  | succ i ih =>
    rw [Nat.testBit_succ,Nat.testBit_succ]
    by_cases he : m % 2 = 1
    · rw [show (m-1)/2 = m/2 by omega]
      exact ⟨fun h => ⟨h.1,0,by omega,by simpa [Nat.testBit_zero] using he⟩,fun h => ⟨h.1,h.1⟩⟩
    · rw [show (m-1)/2 = m/2-1 by omega, ih]
      constructor
      · rintro ⟨h,j,hj,hb⟩
        exact ⟨h,j+1,by omega,by rwa [Nat.testBit_succ]⟩
      · rintro ⟨h,j,hj,hb⟩
        cases j with
        | zero => simp [Nat.testBit_zero,he] at hb
        | succ j => exact ⟨h,j,by omega,by rwa [Nat.testBit_succ] at hb⟩

theorem full_mask (n : ℕ) : mask (List.range n) = 2^n-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr (by rw [bit,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,List.mem_range])

theorem mask_lt {n : ℕ} {xs : List ℕ} (h : ∀ p ∈ xs, p < n) :
    mask xs < 2^n := by
  by_cases hz : mask xs = 0
  · rw [hz]; exact Nat.two_pow_pos _
  exact (Nat.log2_lt hz).mp (h _ (bit.mp (Nat.testBit_log2 hz)))

theorem mask_nonzero (i : ℕ) (xs : List ℕ) : mask (i::xs) ≠ 0 := by
  have h : (mask (i::xs)).testBit i = true := bit.mpr List.mem_cons_self
  intro he
  simp [he] at h

theorem drop_first {i : ℕ} {xs : List ℕ} (h : ∀ j ∈ xs, i < j) :
    clearLow (mask (i::xs)) = mask xs := by
  refine Nat.eq_of_testBit_eq fun k => Bool.eq_iff_iff.mpr ?_
  simp only [clear_bit,bit,List.mem_cons]
  constructor
  · rintro ⟨rfl|hk,j,hj,hj'⟩
    · rcases hj' with rfl|hl
      · omega
      · have := h j hl;omega
    · exact hk
  · exact fun hk => ⟨Or.inr hk,i,h _ hk,Or.inl rfl⟩

/-- Mathematical semantics of countr_zero on a nonzero unsigned word. -/
def leastSet (m : ℕ) :=
  if h : m ≠ 0 then Nat.find (show ∃ i, m.testBit i = true from ⟨_, Nat.testBit_log2 h⟩)
  else 0

theorem least_set {i : ℕ} {xs : List ℕ} (h : ∀ j ∈ xs, i < j) :
    leastSet (mask (i::xs)) = i := by
  rw [leastSet,dite_eq_left (mask_nonzero _ _),Nat.find_eq_iff]
  refine ⟨bit.mpr List.mem_cons_self,?_⟩
  intro j hj hb
  rcases List.mem_cons.mp (bit.mp hb) with rfl|hh
  · omega
  · have := h j hh;omega

/-- The bit_width(mask)-1 pivot is the head of the descending index list. -/
theorem highest_set {i : ℕ} {xs : List ℕ} (h : ∀ j ∈ xs, j < i) :
    (mask (i::xs)).log2 = i := by
  have hn := mask_nonzero i xs
  have hl := bit.mp (Nat.testBit_log2 hn)
  rcases List.mem_cons.mp hl with e|he
  · exact e
  · have hh := (Nat.log2_lt hn).mp (h _ he)
    have hb : (mask (i::xs)).testBit i = true := bit.mpr List.mem_cons_self
    simp [Nat.testBit_lt_two_pow hh] at hb

def bits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,m => if m = 0 then [] else leastSet m :: bits k (clearLow m)

theorem bits_sorted {xs : List ℕ} {k : ℕ} (h : xs.Pairwise (· < ·))
    (hl : xs.length ≤ k) : bits k (mask xs) = xs := by
  induction xs generalizing k with
  | nil => cases k <;> simp [bits,mask]
  | cons i xs ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      have hs := List.pairwise_cons.mp h
      rw [bits,ite_eq_right (mask_nonzero _ _),least_set hs.1,drop_first hs.1,ih hs.2 (by simpa using hl)]

theorem xor_remove {xs b : List ℕ} (hb : b ⊆ xs) :
    (mask xs ^^^ mask b) = mask (without xs b) := by
  refine Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ?_
  rw [Nat.testBit_xor,bit,mem_without]
  by_cases h : i ∈ b
  · simp [bit.mpr h,bit.mpr (hb h),h]
  · have hu : (mask b).testBit i = false := by simpa using mt bit.mp h
    simp [hu,h,bit]

theorem singleton_test {i : ℕ} {xs : List ℕ} (h : ∀ j ∈ xs, i < j) :
    clearLow (mask (i::xs)) = 0 ↔ xs = [] := by
  rw [drop_first h]
  cases xs with
  | nil => simp [mask]
  | cons j ys => simp [mask_nonzero]

theorem one_shift (i : ℕ) : 1 <<< i = mask [i] := by
  simp [Nat.shiftLeft_eq,mask]

theorem clear_peak {i : ℕ} {xs : List ℕ} (h : ∀ j ∈ xs, j < i) :
    mask (i::xs) ^^^ (1 <<< i) = mask xs := by
  rw [one_shift,xor_remove (by simp : [i] ⊆ i::xs)]
  congr 1
  simp [without]
  exact fun j hj => (h j hj).ne

theorem mask_reverse (xs : List ℕ) : mask xs.reverse = mask xs := by
  refine Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ?_
  simp only [bit,List.mem_reverse]

end Audit.Cpp
