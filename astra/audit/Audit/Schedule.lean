import Audit.Jobs
open Finset
namespace Audit.Exec

theorem fork_eq (jobs : Queue) (f : Worker → Paths) :
    fork jobs f = jobs.flatMap f := by
  rw [fork,List.flatMap_map]
  rfl

theorem restore_put (s : Node) (p q d r l : ℕ) (v : ℤ) (L : Paths) :
    restore (put s p q d v r l) L = restore s (L.map (insert d)) := by
  simp only [restore,put,List.toFinset_cons,List.map_map,Function.comp_def,
    insert_union,union_insert]

theorem enqueue_eq (g : Worker → Paths) (Q : QueueNext) (f : Next)
    (hx : ∀ s k, (Q s k).flatMap g = restore s (f s k))
    (xs : List Move) (s : Node) (k : ℕ) (z : ℤ) :
    (enqueue Q xs s k z).flatMap g = restore s (loop false f xs s k z) := by
  induction xs generalizing s k z with
  | nil =>
    rw [enqueue,loop]
    split
    · apply hx
    · rfl
  | cons x xs ih =>
    rw [enqueue,loop]
    simp only [Bool.not_false,Bool.true_and]
    split
    · split
      · apply ih
      · rw [List.flatMap_append,ih,ih,restore_put,appendYes_eq]
        exact (List.map_append).symm
    · rfl

theorem produce_eq (bs rest : List Batch) (f : Next) (s : Node) (k : ℕ) :
    (produce bs s k).flatMap (work f rest) = restore s (runCore f (bs ++ rest) s k) := by
  induction bs generalizing s k with
  | nil => simp [produce,work]
  | cons b bs ih =>
    rw [produce,List.cons_append,runCore]
    dsimp only
    split
    · rfl
    · unfold useOffers
      cases b.options with
      | nil => rfl
      | cons o os =>
        dsimp only
        apply enqueue_eq
        intro u m
        apply ih

theorem parallel_eq (t d : ℕ) : parallel t d = solve t := by
  unfold parallel pending
  dsimp only
  rw [fork_eq,produce_eq,List.take_append_drop]
  change restore (seed t) (solve t) = solve t
  simp [restore,seed]

theorem normalize_perm (l : Paths) : ((normalize l).map List.toFinset).Perm l := by
  have h := (List.mergeSort_perm (l.map fun s => s.sort (· ≤ ·)) before).map List.toFinset
  simpa [normalize,Function.comp_def] using h

theorem normalize_raw (l : Paths) (hl : l.Nodup) : (normalize l).Nodup := by
  exact List.Nodup.of_map _ ((normalize_perm l).nodup_iff.mpr hl)

end Audit.Exec
