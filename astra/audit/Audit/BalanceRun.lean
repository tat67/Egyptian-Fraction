import Audit.Weight
open Finset SemiprimeEgypt
namespace Audit.Exec

variable {n p q i j : ℕ} {a : ℤ} {m : Sheet} {ps : List ℕ}

theorem reverse_keys (p : ℕ) (w : Sheet) (ps : List ℕ) :
    (reverseDP p w ps).2.map Prod.fst = ps := by
  induction ps with
  | nil => rfl
  | cons i is ih => simp only [reverseDP,List.map_cons,ih]

theorem Balanced.forward (h : Balanced n a m) (hp : p < n) (xs : List (ℕ × Row))
    (hx : ∀ i ∈ xs.map Prod.fst, i < n) (f : Row) :
    Balanced n a (forwardDP p xs m f) := by
  induction xs generalizing m f with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨j,g⟩ := x
    have hh : ∀ i ∈ xs.map Prod.fst, i < n :=
      fun i hi => hx i (List.mem_cons_of_mem _ hi)
    rw [forwardDP]
    split
    · exact ih h hh f
    · next hn =>
      exact ih (h.transfer hp (hx j List.mem_cons_self) hn _ _) hh _

theorem Balanced.turn (h : Balanced n a m) (hp : p < n) (H : ∀ i ∈ ps, i < n) (b : Sheet) :
    Balanced n a (Exec.turn ps b m p) :=
  h.forward hp _ (by rw [reverse_keys]; exact H) _

theorem Balanced.turns (h : Balanced n a m) (H : ∀ i ∈ ps, i < n)
    (xs : List ℕ) (hx : ∀ i ∈ xs, i < n) (b : Sheet) :
    Balanced n a (xs.foldl (Exec.turn ps b) m) := by
  induction xs generalizing m with
  | nil => exact h
  | cons i is ih =>
    rw [List.foldl_cons]
    exact ih (h.turn (hx _ List.mem_cons_self) H b) (fun j hj => hx _ (List.mem_cons_of_mem _ hj))

theorem Balanced.rounds (h : Balanced n a m) (H : ∀ i ∈ ps, i < n) (b : Sheet) (k : ℕ) :
    Balanced n a (Exec.rounds ps b k m) := by
  induction k generalizing m with
  | zero => exact h
  | succ k ih => exact ih (h.turns H ps H b)

theorem rate_range (ha : a ∈ coreRates) : 0 < a ∧ a ≤ (U:ℤ) := by
  simp only [coreRates,List.mem_cons,List.not_mem_nil,or_false] at ha
  unfold U
  omega

theorem balance_ok (q : ℕ) (ha : a ∈ coreRates) (b : Sheet) :
    Balanced (q+1) a (balance q a b) := by
  obtain ⟨h1,h2⟩ := rate_range ha
  apply (initial_balanced h1 h2 _).rounds
  intro i hi
  have hm : i ∈ primes (q+1) := by simpa using hi
  exact (mem_primes.mp hm).2

theorem Balanced.mirror (h : Balanced n a m) (hp : p < n) (hq : q < n) (hn : p ≠ q) :
    Exec.mirror a m p q = atW m p q := by
  rw [Exec.mirror]
  split
  · rfl
  · have hh := h.sum p q hp hq hn; omega

theorem cpp_split (q : ℕ) (ha : a ∈ coreRates) (b : Sheet) (hi : i ≤ q)
    (hj : j ≤ q) (hn : i ≠ j) :
    let m := balance q a b
    atW m i j + atW m j i = score a (i*j) ∧ |atW m i j| ≤ (U:ℤ) ∧
    mirror a m i j = atW m i j := by
  have h := balance_ok q ha b
  exact ⟨h.sum i j (by omega) (by omega) hn,h.bound i j (by omega) (by omega),
    h.mirror (by omega) (by omega) hn⟩
end Audit.Exec
