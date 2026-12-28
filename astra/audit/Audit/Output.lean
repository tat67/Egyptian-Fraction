import Audit.LCM
import Audit.Listed
open Finset SemiprimeEgypt
namespace Audit.Output
open Data

def safeD (D : ℕ) (row : List ℕ) : Bool :=
  decide (0 < D ∧ D ≤ Cpp.max128/48) &&
    row.all (fun d => decide (D % d = 0 ∧ d ≤ Cpp.max64))

def testRows : List ℕ → List (List ℕ) → Bool
  | [],[] => true
  | D::ds,row::rows => safeD D row && testRows ds rows
  | _,_ => false

def ValidRow (row : List ℕ) : Prop :=
  row.Nodup ∧ Target row.toFinset ∧ (∀ d ∈ row, 0 < d ∧ d ≤ Cpp.max64) ∧
    Cpp.report row = some true

theorem valid (c : Cert) {D : ℕ} (h : safeD D c.terms = true) : ValidRow c.terms := by
  simp only [safeD,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have hp : ∀ d ∈ c.terms, 0 < d := fun d hd =>
    (c.target.1 d (List.mem_toFinset.mpr hd)).pos
  have hn := asc_nodup c.sorted
  refine ⟨hn,c.target,fun d hd => ⟨hp d hd,(h.2 d hd).2⟩,?_⟩
  rw [Cpp.report_passes hn hp h.1.1
    (fun d hd => Nat.dvd_iff_mod_eq_zero.mpr (h.2 d hd).1) h.1.2,decide_eq_true c.target.2.2]

theorem validated {cs : List Cert} {ds : List ℕ} (h : testRows ds (cs.map Cert.terms) = true) :
    ∀ row ∈ cs.map Cert.terms, ValidRow row := by
  induction cs generalizing ds with
  | nil => simp
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [List.map_cons,testRows,Bool.and_eq_true] at h
      intro l hl
      rcases List.mem_cons.mp hl with rfl|hx
      · exact valid c h.1
      · exact ih h.2 _ hx

structure Verified (rows : List (List ℕ)) : Prop where
  length : rows.length = 643
  noDuplicates : (rows.map List.toFinset).Nodup
  accepted : ∀ row ∈ rows, ValidRow row
  exactListed : (rows.map List.toFinset).toFinset = listed

theorem verified {rows : List (List ℕ)} {cs : List Cert} {ds : List ℕ}
    (h : cs.Perm records) (he : rows = cs.map Cert.terms) (ht : testRows ds rows = true) :
    Verified rows := by
  subst rows
  have hu : ((cs.map Cert.terms).map List.toFinset).Perm (records.map Cert.graph) := by
    rw [List.map_map]
    exact h.map _
  have hn := hu.nodup_iff.mpr records_nodup
  have hm : ((cs.map Cert.terms).map List.toFinset).toFinset = listed := by
    ext t
    exact List.mem_toFinset.trans (hu.mem_iff.trans List.mem_toFinset.symm)
  refine ⟨?_,hn,validated ht,hm⟩
  have hc := listed_card
  rw [← hm,List.toFinset_card_of_nodup hn,List.length_map] at hc
  exact hc

end Audit.Output
