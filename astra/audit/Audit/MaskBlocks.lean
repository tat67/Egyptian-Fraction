import Audit.Masks
namespace Audit.Cpp
open Bitmap Exec

/-- Nonempty continuations of the current block, in prefix order.
First choose the lowest available bit and recurse with that bit removed.
After returning, try the next starting bit without the previous choice. -/
def extensions : ℕ → ℕ → List (List ℕ)
  | 0,_ => []
  | k+1,m => if m = 0 then [] else
    let rest := extensions k (clearLow m)
    (([]::rest).map (leastSet m :: ·)) ++ rest

theorem prefix_permutation {l : List ℕ} (i : ℕ) (r : List (List ℕ))
    (h : ([]::r).Perm l.sublists') :
    ([]::((([]::r).map (i::·)) ++ r)).Perm (i::l).sublists' := by
  rw [List.sublists'_cons]
  exact (List.Perm.cons [] List.perm_append_comm).trans (h.append (h.map (i::·)))

theorem extension_perm {k : ℕ} {l : List ℕ}
    (hs : l.Pairwise (· < ·)) (hk : l.length ≤ k) :
    ([]::extensions k (mask l)).Perm l.sublists' := by
  induction l generalizing k with
  | nil => cases k <;> simp [mask,extensions]
  | cons i l ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hh := List.pairwise_cons.mp hs
      rw [extensions,ite_eq_right (mask_nonzero _ _),drop_first hh.1,least_set hh.1]
      exact prefix_permutation _ _ (ih hh.2 (by simpa using hk))

def blockChoices (k m : ℕ) : List (List ℕ) :=
  ([]::extensions k m).map List.reverse

theorem all_blocks {k : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· > ·))
    (hk : xs.length ≤ k) : (blockChoices k (mask xs)).Perm xs.sublists := by
  have h := (extension_perm (List.pairwise_reverse.mpr hs : xs.reverse.Pairwise (· < ·))
    (show xs.reverse.length ≤ k by simpa)).map List.reverse
  rw [mask_reverse,← List.sublists_reverse,List.reverse_reverse] at h
  exact h

theorem choices_nodup {k : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· > ·))
    (hk : xs.length ≤ k) : (blockChoices k (mask xs)).Nodup :=
  (all_blocks hs hk).nodup_iff.mpr (List.nodup_sublists.mpr hs.nodup)

theorem sub_choice {k : ℕ} {xs b : List ℕ}
    (hs : xs.Pairwise (· > ·)) (hk : xs.length ≤ k)
    (hb : b ∈ blockChoices k (mask xs)) : b.Sublist xs :=
  List.mem_sublists.mp ((all_blocks hs hk).mem_iff.mp hb)

theorem decode_desc {n : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· > ·))
    (hn : xs.length ≤ n) : (bits n (mask xs)).reverse = xs := by
  have hu := bits_sorted (List.pairwise_reverse.mpr hs : xs.reverse.Pairwise (· < ·))
    (show xs.reverse.length ≤ n by simpa)
  rw [mask_reverse] at hu
  rw [hu,List.reverse_reverse]

theorem singleton_desc {i : ℕ} {xs : List ℕ} (hs : (i::xs).Pairwise (· > ·)) :
    clearLow (mask (i::xs)) = 0 ↔ xs = [] := by
  have h : (i::xs).reverse.Pairwise (· < ·) := List.pairwise_reverse.mpr hs
  rw [← mask_reverse (i::xs)]
  generalize he : (i::xs).reverse = ys at h ⊢
  have hh := congrArg List.length he
  simp only [List.length_reverse,List.length_cons] at hh
  cases ys with
  | nil => simp at hh
  | cons j ys =>
    rw [singleton_test (List.pairwise_cons.mp h).1,← List.length_eq_zero_iff,
        ← List.length_eq_zero_iff (l:=xs)]
    simp only [List.length_cons] at hh
    omega

end Audit.Cpp
