import Audit.Prefix
import Audit.Transcript
namespace Audit.Exec

def mergedJobs (t : ℕ) : List Fragment :=
  prefixJobs t ++ ((pending t 1).1.drop 8).map (fun j => ((pending t 1).2,j))

theorem merge_split (f : Next) (bs : List Batch) (l : Queue) (w : ℕ) :
    (((l.take w).flatMap (spread bs)) ++ ((l.drop w).map fun j => (bs,j))).flatMap (leaf f)
      = l.flatMap (work f bs) := by
  rw [List.flatMap_append,List.flatMap_assoc,List.flatMap_map]
  simp only [spread_eval]
  change (l.take w).flatMap (work f bs) ++ (l.drop w).flatMap (work f bs) = _
  rw [← List.flatMap_append,List.take_append_drop]

theorem merged_eq (t : ℕ) :
    (mergedJobs t).flatMap (cachedLeaf t (tailBatches (503-t) t)) = parallel t 1 := by
  have h : parallel t 1 = (pending t 1).1.flatMap (work (afterCore t) (pending t 1).2) :=
    fork_eq _ _
  rw [h]
  exact merge_split (afterCore t) (pending t 1).2 (pending t 1).1 8

theorem prefix_eq (t : ℕ) :
    (prefixJobs t).flatMap (cachedLeaf t (tailBatches (503-t) t)) =
    slice (pending t 1).1 (work (reuse t (table t)) (pending t 1).2) 0 8 := by
  rw [slice,List.drop_zero,reuse_eq]
  change (((pending t 1).1.take 8).flatMap (spread (pending t 1).2)).flatMap
    (leaf (afterCore t)) = _
  rw [List.flatMap_assoc]
  simp only [spread_eval]

namespace Ledger

def fnMerged := cachedLeaf 83 (tailBatches (503-83) 83)

theorem viaMerged {xs : List Span} {n : ℕ} (ht : tiled xs 0 n = true)
    (hc : total xs = 643) (hn : (mergedJobs 83).length ≤ n) (hu : Upper (mergedJobs 83) fnMerged xs) :
    (parallel 83 1).length = 643 := by
  have h := bound hn ht hu
  rw [List.drop_zero,fnMerged,merged_eq,hc] at h
  exact Nat.le_antisymm h at_least

end Ledger
end Audit.Exec
