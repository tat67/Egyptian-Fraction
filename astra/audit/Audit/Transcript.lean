import Audit.SpreadProof

namespace Audit.Exec
namespace Ledger

/-- In increasing order, start offset, number of jobs and reported row count.
Neighboring zero chunks can be coalesced without changing book totals. -/
abbrev Span := ℕ × ℕ × ℕ

def tiled : List Span → ℕ → ℕ → Bool
  | [],i,n => i == n
  | (j,w,_)::xs,i,n => i == j && 0 < w && tiled xs (i+w) n

def total (xs : List Span) := (xs.map fun a => a.2.2).sum

/-- A remaining computation, *not* implied by matching file digests or totals. -/
def Upper {α : Type} (jobs : List α) (f : α → Paths) (xs : List Span) : Prop :=
  ∀ a ∈ xs, (((jobs.drop a.1).take a.2.1).flatMap f).length ≤ a.2.2

theorem bound {α : Type} {jobs : List α} {f : α → Paths} {xs : List Span}
    {i n : ℕ} (hn : jobs.length ≤ n) (ht : tiled xs i n = true) (hu : Upper jobs f xs) :
    ((jobs.drop i).flatMap f).length ≤ total xs := by
  induction xs generalizing i with
  | nil =>
    have h : i = n := by simpa [tiled] using ht
    simp [h,List.drop_eq_nil_of_le hn]
  | cons a xs ih =>
    obtain ⟨j,w,c⟩ := a
    simp only [tiled,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
    obtain ⟨⟨rfl,_⟩,ht⟩ := ht
    have h1 := hu (i,w,c) List.mem_cons_self
    have h2 := ih ht (fun b hb => hu b (List.mem_cons_of_mem _ hb))
    have cut := List.take_append_drop w (jobs.drop i)
    rw [← cut,List.flatMap_append,List.length_append,List.drop_drop]
    exact Nat.add_le_add h1 h2

def fn79 := cachedLeaf 79 (tailBatches (503-79) 79)
def fn83 := work (reuse 83 (table 83)) (pending 83 1).2

theorem via79 {xs : List Span} {n : ℕ} (ht : tiled xs 0 n = true)
    (hc : total xs = 643) (hn : (frontier 79).length ≤ n) (hu : Upper (frontier 79) fn79 xs) :
    (parallel 83 1).length = 643 := by
  have h := bound hn ht hu
  rw [List.drop_zero,fn79,frontier_eq,← independent.length_eq,hc] at h
  exact Nat.le_antisymm h at_least

theorem via83 {xs : List Span} {n : ℕ} (ht : tiled xs 0 n = true)
    (hc : total xs = 643) (hn : (pending 83 1).1.length ≤ n)
    (hu : Upper (pending 83 1).1 fn83 xs) : (parallel 83 1).length = 643 := by
  have h := bound hn ht hu
  rw [List.drop_zero,fn83,reuse_eq,← fork_eq,hc] at h
  exact Nat.le_antisymm h at_least

end Ledger
end Audit.Exec
