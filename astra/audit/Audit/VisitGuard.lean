import Audit.RouteCode
open Finset SemiprimeEgypt
namespace Audit.Cpp
open Exec

variable {S : SetN} {t q : ℕ} {a : Active} {b : List ℕ} {c : Array Bool}

theorem charged {q h : ℕ} {r : Demand} {xs b : List ℕ} (hb : b ∈ frugal q r xs h) :
    chargeList q r b ≤ h := by
  induction xs generalizing h b with
  | nil => simp [frugal] at hb; simp [hb,chargeList]
  | cons p xs ih =>
    rw [frugal] at hb
    split at hb
    · simp at hb; simp [hb,chargeList]
    dsimp only at hb
    split at hb
    · next he =>
      rcases List.mem_append.mp hb with hx|hx
      · exact ih hx
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
      have hh := ih hs
      change spend p q (r p) + chargeList q r s ≤ h
      omega
    · exact ih hb

theorem visit_change (h : Tracks S t a) (hs : Inside S t) (ht : t ≤ q)
    (hq : q.Prime) (hb : b.toFinset ⊆ primes q) (hd : b.Nodup) :
    (evolve a q b).count + (evolve a q b).ps.length =
      a.count + a.ps.length + chargeList q a.r b + flag (update a.r q b q) := by
  have hn := h.evolve hs ht hq hb hd
  have he : chargeList q a.r b = ∑ p ∈ b.toFinset, spend p q (due S p).val := by
    rw [chargeList,← List.sum_toFinset _ hd]
    refine sum_congr rfl ?_
    intro p hp
    rw [h.rem p (mem_primes.mp (hb hp)).1]
  have hr : update a.r q b q = (due (S ∪ Star.block b.toFinset q) q).val := hn.rem q hq
  rw [hn.count,hn.length,h.count,h.length,head_count _ hq,← Nat.add_assoc,
    block_spend (hs.mono ht) hq hb,hs.skip ht,he,hr,flag]
  simp only [ZMod.val_eq_zero]

/-- Exact C++ test for calling direct on a nonempty selection. The q flag is
charged once, after all chosen smaller endpoints have been updated. -/
theorem visit_spare (h : Tracks S t a) (hs : Inside S t) (hc : CacheOK c)
    (ht : t ≤ q) (hq : q.Prime) (hroom : a.count + a.ps.length ≤ 48)
    (hb : b ∈ candidates a c q) :
    flag (update a.r q b q) ≤ a.room - chargeList q a.r b ↔
    (evolve a q b).count + (evolve a q b).ps.length ≤ 48 := by
  obtain ⟨hd,_,hsub⟩ := h.cand hc ht hb
  have hh : chargeList q a.r b ≤ a.room := charged (List.mem_filter.mp hb).1
  rw [visit_change h hs ht hq hsub hd]
  unfold Active.room at *
  omega

theorem prefix_debt (a : Active) (q : ℕ) (b s : List ℕ) :
    (evolve a q (b ++ s)).debt ≤ (evolve a q b).debt := by
  simp only [evolve,List.map_append,List.sum_append,Nat.cast_add]
  omega

theorem visit_cut (a : Active) (q : ℕ) (b s : List ℕ) (hne : s ≠ [])
    (hc : 48 ≤ (evolve a q b).count ∨ (evolve a q b).debt < -48) :
    48 < (evolve a q (b++s)).count + (evolve a q (b++s)).ps.length ∨
      (evolve a q (b++s)).debt < -48 := by
  rcases hc with h|h
  · have := List.length_pos_iff.mpr hne
    left
    simp only [evolve,List.length_append] at *
    omega
  · exact Or.inr ((prefix_debt a q b s).trans_lt h)

theorem impossible_child (c : Array Bool) (k t : ℕ) (x : Active)
    (h : 48 < x.count + x.ps.length ∨ x.debt < -48) : direct c k t x = [] := by
  cases k with
  | zero => rfl
  | succ k => rw [direct,ite_eq_left h]

end Audit.Cpp

