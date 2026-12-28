import Audit.Jobs
namespace Audit.Exec

/-- Materialize each finite list as a closed value, shared by all continuations. -/
@[noinline] def table83 : List Batch := tailBatches (503-83) 83
@[noinline] def table79 : List Batch := tailBatches (503-79) 79

@[noinline] def table (t : ℕ) : List Batch :=
  if t = 83 then table83 else if t = 79 then table79 else tailBatches (503-t) t

def reuse (t : ℕ) (bs : List Batch) : Next :=
  connect 503 t (runTail (driver (primeCache 1000001)) 503 bs)

theorem table_eq (t : ℕ) : table t = tailBatches (503-t) t := by
  unfold table
  split
  · next h => subst t; rfl
  split
  · next h => subst t; rfl
  · rfl

theorem reuse_eq (t : ℕ) : reuse t (table t) = afterCore t := by
  rw [table_eq]
  rfl

end Audit.Exec
