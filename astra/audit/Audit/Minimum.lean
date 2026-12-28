import Audit.Use221
import Audit.Skip221
import Audit.Listed

open Finset
namespace Audit
theorem lower46 {T : Finset ℕ} (hs : Target T) : 46 ≤ T.card := by
  by_cases h : 221 ∈ T
  · exact Dual.case_bound (u := true) Dual.Use221.accepted Dual.Use221.gap hs (decide_eq_true h)
  · exact Dual.case_bound (u := false) Dual.Skip221.accepted Dual.Skip221.gap hs (decide_eq_false h)

theorem minimum_window :
    (∃ T, Target T ∧ T.card = 47) ∧ (∀ T, Target T → 46 ≤ T.card) := by
  have h := Data.listed47
  have hn : 0 < #{T ∈ Data.listed | T.card = 47} := by omega
  obtain ⟨T,hT⟩ := card_pos.mp hn
  have ⟨ht,hc⟩ := mem_filter.mp hT
  exact ⟨⟨T,Data.explicit_643.2.1 T ht,hc⟩,fun _ h => lower46 h⟩
end Audit
