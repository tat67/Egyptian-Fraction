import Audit.Raw79
import Audit.Raw83
import Audit.Observed79
import Audit.ObservedMerged

open Finset SemiprimeEgypt
namespace Audit
namespace Output
open Data Exec

/-- A permutation of the actual *literal* rows. This is independent of the
external reference-file comparison and of the count of the search. -/
theorem same_rows : rows83.Perm rows79 := by
  rw [terms83,terms79]
  exact (order83.trans order79.symm).map _

theorem Verified.group {rows : List (List ℕ)} (h : Verified rows) :
    #{T ∈ (rows.map List.toFinset).toFinset | T.card = 47} = 23 ∧
    #{T ∈ (rows.map List.toFinset).toFinset | T.card = 48} = 620 := by
  rw [h.exactListed]
  exact ⟨listed47,listed48⟩

theorem observed_counts :
    rows83.length = 643 ∧ rows79.length = 643 ∧
    #{T ∈ (rows83.map List.toFinset).toFinset | T.card = 47} = 23 ∧
    #{T ∈ (rows83.map List.toFinset).toFinset | T.card = 48} = 620 :=
  ⟨raw83.length,raw79.length,raw83.group⟩

set_option maxRecDepth 12000 in
theorem listed_sizes {T : Finset ℕ} (h : T ∈ listed) : T.card = 47 ∨ T.card = 48 := by
  have hc : records.all (fun c => decide (c.k = 47 ∨ c.k = 48)) = true := by decide +kernel
  obtain ⟨c,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  rw [Cert.graph,c.count]
  exact of_decide_eq_true (List.all_eq_true.mp hc c hm)

theorem Verified.entries {rows : List (List ℕ)} (hv : Verified rows) (T : Finset ℕ) :
    T ∈ rows.map List.toFinset ↔ T ∈ listed := by
  rw [← List.mem_toFinset,hv.exactListed]

/-- The logical gap between kernel-checked output and completeness of a literal list. -/
theorem Verified.iff_complete {rows : List (List ℕ)} (hv : Verified rows) :
    Complete (rows.map List.toFinset) ↔ (parallel 83 1).length = 643 := by
  rw [← numerical_obligation]
  constructor
  · intro h T
    exact (h.spec T).symm.trans (hv.entries T)
  · intro h
    exact ⟨hv.noDuplicates,fun T => (hv.entries T).trans (h T).symm⟩

/-- The result of the *mathematical* function agrees with the printed rows
exactly when the single upper-bound obligation holds. -/
theorem Verified.iff_perm {rows : List (List ℕ)} (hv : Verified rows) :
    (parallel 83 1).Perm (rows.map List.toFinset) ↔ (parallel 83 1).length ≤ 643 := by
  constructor
  · intro h
    have hh := h.length_eq
    rw [List.length_map,hv.length] at hh
    exact hh.le
  · intro h
    exact exhaustive83.same (hv.iff_complete.mpr (Nat.le_antisymm h at_least))

theorem conditional_minimum (h : (parallel 83 1).length ≤ 643) :
    (∃ T, Target T ∧ T.card = 47) ∧ (∀ T, Target T → 47 ≤ T.card) := by
  refine ⟨minimum_window.1,fun T hT => ?_⟩
  have := listed_sizes ((exhaustive83.classification_iff.mpr h T).mp hT)
  omega

theorem open_goal :
    Complete (rows83.map List.toFinset) ↔ (parallel 83 1).length = 643 :=
  raw83.iff_complete

end Output
end Audit
