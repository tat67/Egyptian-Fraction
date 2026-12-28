import Audit.Records00
import Audit.Records01
import Audit.Records02
import Audit.Records03
import Audit.Records04
import Audit.Records05
import Audit.Records06
import Audit.Records07
import Audit.Records08
import Audit.Records09
import Audit.Records10

open Finset SemiprimeEgypt
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
namespace Audit.Data
def records : List Cert := recs00 ++ recs01 ++ recs02 ++ recs03 ++ recs04 ++ recs05 ++ recs06 ++ recs07 ++ recs08 ++ recs09 ++ recs10

def listed := select records

theorem records_nodup : (records.map Cert.graph).Nodup :=
  distinct (by decide +kernel)

theorem listed_card : listed.card = 643 := by
  rw [listed, select, List.toFinset_card_of_nodup records_nodup, List.length_map]
  decide +kernel

theorem listed47 : #{T ∈ listed | T.card = 47} = 23 := by
  rw [listed, group_count records records_nodup]
  decide +kernel

theorem listed48 : #{T ∈ listed | T.card = 48} = 620 := by
  rw [listed, group_count records records_nodup]
  decide +kernel

theorem explicit_643 : listed.card = 643 ∧ (∀ T ∈ listed, Target T) ∧
    #{T ∈ listed | T.card = 47} = 23 ∧ #{T ∈ listed | T.card = 48} = 620 :=
  ⟨listed_card, fun _ ht => solutions records ht, listed47, listed48⟩

theorem classification_iff_upper {s : Finset (Finset ℕ)}
    (hs : ∀ T, T ∈ s ↔ Target T) : (∀ T, Target T ↔ T ∈ listed) ↔ s.card ≤ 643 := by
  have hsub : listed ⊆ s := fun T ht => (hs T).mpr (solutions records ht)
  constructor
  · intro h
    have e : s = listed := Finset.ext fun t => (hs t).trans (h t)
    exact e ▸ listed_card.le
  · intro hh
    have e : listed = s := eq_of_subset_of_card_le hsub (hh.trans listed_card.ge)
    rw [e]
    exact fun t => (hs t).symm

end Audit.Data
