import Mathlib.Data.Finset.Sort

namespace Audit.Bitmap

def mask : List ℕ → ℕ
  | [] => 0
  | n::xs => (2^n) ||| mask xs

theorem bit {xs : List ℕ} {p : ℕ} :
    (mask xs).testBit p = true ↔ p ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons n xs ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      ih,List.mem_cons,eq_comm (a:=n)]

/-- Starting from a duplicate-free list, covering its bits with no more entries
suffices to prove a permutation. Inputs need not be sorted. -/
theorem perm {xs ys : List ℕ} (hy : ys.Nodup)
    (he : mask xs = mask ys ∧ xs.length ≤ ys.length) : xs.Perm ys := by
  refine List.Perm.symm (List.Subperm.perm_of_length_le (hy.subperm ?_) he.2)
  intro p hp
  rw [← bit,he.1,bit]
  exact hp

theorem range_perm {n : ℕ} {xs : List ℕ}
    (h : mask xs = mask (List.range n) ∧ xs.length ≤ n) :
    xs.Perm (List.range n) :=
  perm List.nodup_range ⟨h.1, by simpa using h.2⟩

end Audit.Bitmap
