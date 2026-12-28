import Audit.RouteCode
import Audit.Search

namespace Audit.Exec

/-- Exact enumeration in the executable, with no conditions on a continuation. -/
theorem exhaustive {t : ℕ} (ht : 79 ≤ t) (hu : t ≤ 503) (depth : ℕ) :
    Complete (parallel t depth) := by
  rw [parallel_eq]
  have h := solve_ok ht hu
  exact ⟨h.1,h.2⟩

theorem exhaustive83 : Complete (parallel 83 1) := exhaustive (by decide) (by decide) 1
theorem exhaustive79 : Complete (parallel 79 1) := exhaustive (by decide) (by decide) 1
theorem independent : List.Perm (parallel 83 1) (parallel 79 1) :=
  exhaustive83.same exhaustive79

theorem refines {t : ℕ} (ht : 79 ≤ t) (hu : t ≤ 503) (depth : ℕ)
    (π : Star.Pick) (policy : Policy) (stop : ℕ) :
    List.Perm (parallel t depth) (raw π policy t stop) :=
  (exhaustive ht hu depth).same (raw_exact π policy t stop ht)

def displayed (t depth : ℕ) := normalize (parallel t depth)

theorem displayed_exact {t : ℕ} (ht : 79 ≤ t) (hu : t ≤ 503) (depth : ℕ) :
    Complete ((displayed t depth).map List.toFinset) := by
  have h := exhaustive ht hu depth
  have p := normalize_perm (parallel t depth)
  exact ⟨p.nodup_iff.mpr h.raw,fun T => p.mem_iff.trans (h.spec T)⟩

theorem at_least : 643 ≤ (parallel 83 1).length := exhaustive83.lower

theorem final_iff {l : Paths} (h : Complete l) :
    (∀ T, Target T ↔ T ∈ Data.listed) ↔ l.length = 643 := by
  rw [h.classification_iff]
  have := h.lower
  omega

/-- Closed numerical goal. This is an equivalence, not a proof of its RHS. -/
theorem numerical_obligation :
    (∀ T, Target T ↔ T ∈ Data.listed) ↔ (parallel 83 1).length = 643 :=
  final_iff exhaustive83

theorem displayed_obligation :
    (∀ T, Target T ↔ T ∈ Data.listed) ↔ (displayed 83 1).length = 643 := by
  have h := final_iff (displayed_exact (t := 83) (by decide) (by decide) 1)
  rw [List.length_map] at h
  exact h

end Audit.Exec
