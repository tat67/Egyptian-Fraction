import Audit.Sequence
import Audit.Minimum

open Finset SemiprimeEgypt
namespace Audit

/-- A functional specification. No answer file or upper bound on the largest prime is an input. -/
noncomputable def raw (π : Star.Pick) (policy : Policy) (t stop : ℕ) : Paths :=
  walk policy t (fun Y => tail π policy (stop-t) Y t) (coreOrder t) ∅

structure Complete (l : Paths) : Prop where
  raw : l.Nodup
  spec : ∀ T, T ∈ l ↔ Target T

/-- All leaves, in both directions, before sorting, report filtering or deduplication. -/
theorem raw_exact (π : Star.Pick) (policy : Policy) (t stop : ℕ) (ht : 79 ≤ t) :
    Complete (raw π policy t stop) := by
  have h := walk_exact policy (t := t) (S := ∅)
    (finish := fun Y => tail π policy (stop-t) Y t) (by omega)
    (fun _ hl hs => tail_exact π policy _ hs hl ht) (nodup_core t)
    (fun _ hm => mem_core.mp hm) (by simp [Legal]) (by simp [Inside]) (by simp)
  refine ⟨h.raw,fun T => ?_⟩
  rw [raw,h.spec]
  constructor
  · exact fun ⟨he,_⟩ => by simpa using he.sol
  · exact fun hs => ⟨⟨disjoint_empty_left _,by simpa using hs⟩,all_open hs.1 t⟩

theorem Complete.same {a b : Paths} (ha : Complete a) (hb : Complete b) : List.Perm a b :=
  (List.perm_ext_iff_of_nodup ha.raw hb.raw).mpr fun T => (ha.spec T).trans (hb.spec T).symm

theorem threshold_independent (π ρ : Star.Pick) (a b : Policy) :
    List.Perm (raw π a 83 503) (raw ρ b 79 503) :=
  (raw_exact π a 83 503 (by decide)).same (raw_exact ρ b 79 503 (by decide))

theorem targets_finite : Set.Finite {T | Target T} := by
  have hh := raw_exact Star.greatest plain 83 503 (by decide)
  apply (finite_toSet (raw Star.greatest plain 83 503).toFinset).subset
  intro x hx
  exact List.mem_toFinset.mpr ((hh.spec x).mpr hx)

theorem Complete.finset {l : Paths} (hl : Complete l) : ∀ T, T ∈ l.toFinset ↔ Target T :=
  fun T => List.mem_toFinset.trans (hl.spec T)

theorem Complete.lower {l : Paths} (hl : Complete l) : 643 ≤ l.length := by
  have hs : Data.listed ⊆ l.toFinset :=
    fun _ h => (hl.finset _).mpr (Data.explicit_643.2.1 _ h)
  rw [← Data.listed_card,← List.toFinset_card_of_nodup hl.raw]
  exact card_le_card hs

/-- The precise remaining numerical obligation. -/
theorem Complete.classification_iff {l : Paths} (hl : Complete l) :
    (∀ T, Target T ↔ T ∈ Data.listed) ↔ l.length ≤ 643 := by
  rw [Data.classification_iff_upper hl.finset,List.toFinset_card_of_nodup hl.raw]

theorem closed_obligation :
    (∀ T, Target T ↔ T ∈ Data.listed) ↔ (raw Star.greatest plain 83 503).length = 643 := by
  have h := raw_exact Star.greatest plain 83 503 (by decide)
  rw [h.classification_iff]
  have := h.lower
  omega

end Audit
