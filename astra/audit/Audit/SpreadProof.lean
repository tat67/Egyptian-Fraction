import Audit.Segments
import Audit.Spread

namespace Audit.Exec

theorem spread_eval (f : Next) (bs : List Batch) (j : Worker) :
    (spread bs j).flatMap (leaf f) = work f bs j := by
  induction bs generalizing j with
  | nil => simp [spread,leaf]
  | cons b bs ih =>
    rw [spread]
    split
    · rw [List.flatMap_assoc]
      simp only [ih]
      exact produce_eq [b] bs f j.1 j.2
    · simp [leaf]

theorem frontier_eq (t : ℕ) :
    (frontier t).flatMap (cachedLeaf t (tailBatches (503-t) t)) = parallel t 1 := by
  rw [parallel_eq]
  change (spread (coreBatches t (desc t)) (seed t,0)).flatMap (leaf (afterCore t)) = _
  rw [spread_eval]
  change restore (seed t) (solve t) = solve t
  simp [restore,seed]

def chunked {α : Type} (l : List α) (f : α → Paths) : ℕ → List ℕ → Paths
  | _,[] => []
  | off,w::ws => ((l.drop off).take w).flatMap f ++ chunked l f (off+w) ws

theorem chunked_eq {α : Type} (l : List α) (f : α → Paths) (off : ℕ) (ws : List ℕ)
    (h : off + ws.sum = l.length) :
    chunked l f off ws = (l.drop off).flatMap f := by
  induction ws generalizing off with
  | nil =>
    rw [List.sum_nil,Nat.add_zero] at h
    simp [chunked,h]
  | cons w ws ih =>
    rw [List.sum_cons,← Nat.add_assoc] at h
    rw [chunked,ih (off+w) h,← List.drop_drop,← List.flatMap_append,List.take_append_drop]

def expanded (t : ℕ) (ws : List ℕ) :=
  chunked (frontier t) (cachedLeaf t (tailBatches (503-t) t)) 0 ws

theorem expanded_eq {t : ℕ} {ws : List ℕ} (h : ws.sum = (frontier t).length) :
    expanded t ws = parallel t 1 := by
  rw [expanded,chunked_eq _ _ _ _ (by simpa using h),List.drop_zero,frontier_eq]

theorem expanded_complete {t : ℕ} (ht : 79 ≤ t) (hu : t ≤ 503)
    {ws : List ℕ} (h : ws.sum = (frontier t).length) : Complete (expanded t ws) := by
  rw [expanded_eq h]
  exact exhaustive ht hu 1

theorem same_numerical_goal {ws : List ℕ} (h : ws.sum = (frontier 79).length) :
    (expanded 79 ws).length = (parallel 83 1).length := by
  rw [expanded_eq h]
  exact independent.symm.length_eq

end Audit.Exec
