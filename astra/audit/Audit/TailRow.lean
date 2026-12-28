import Audit.PriceRow
open Finset SemiprimeEgypt

namespace Audit.Cpp
open Exec

def rejectRow (s : Node) (k : ℕ) (z : ℤ) : Prop :=
  z < 0 ∨ 48 < s.count+k ∨ s.debt < -48

instance rowDecision (s : Node) (k : ℕ) (z : ℤ) : Decidable (rejectRow s k z) :=
  inferInstanceAs (Decidable (z < 0 ∨ 48 < s.count+k ∨ s.debt < -48))

theorem tail_alive (s : Node) (k : ℕ) (z : ℤ) :
    alive true s k z = true ↔ ¬rejectRow s k z := by
  simp only [alive,rejectRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  simp
  omega

theorem post_reject (finish : Next) (xs : List Move) (s : Node) (k : ℕ) (z : ℤ)
    (h : 48 < s.count+k) : loop true finish xs s k z = [] := by
  have hn : ¬ alive true s k z = true := fun he => (tail_alive s k z).mp he (Or.inr (Or.inl h))
  cases xs <;> rw [loop,ite_eq_right hn]

/-- The C++ tail order with the capacity check *before* storing the chosen term.
The price-adjusted value x.cost is exactly upper(p*q) - price[a]. -/
def tailRow (finish : Next) : List Move → Node → ℕ → ℤ → Paths
  | [],s,k,z => if rejectRow s k z then [] else finish s k
  | x::xs,s,k,z =>
    if rejectRow s k z then [] else
    let u := s.atP x.p
    let v := x.rp u
    let b := z - fetch x.oldP u
    let no := tailRow finish xs s k (b + fetch x.nextP u)
    let nextK := k + flag v - flag u
    if s.count + 1 + nextK ≤ 48 then
      let t := put s x.p x.q x.d x.value v (x.rq (s.atP x.q))
      no ++ (tailRow finish xs t nextK (b + fetch x.nextP v + x.cost)).map (insert x.d)
    else no

theorem tailRow_eq (finish : Next) (xs : List Move) (hz : ∀ x ∈ xs, HighZero x)
    (s : Node) (k : ℕ) (z : ℤ) :
    tailRow finish xs s k z = loop true finish xs s k z := by
  induction xs generalizing s k z with
  | nil =>
    rw [tailRow,loop]
    by_cases h : rejectRow s k z <;> simp [tail_alive,h]
  | cons x xs ih =>
    have he := hz x List.mem_cons_self
    have ht : ∀ y ∈ xs, HighZero y := fun _ hy => hz _ (List.mem_cons_of_mem _ hy)
    rw [tailRow,loop]
    by_cases h : rejectRow s k z
    · simp only [tail_alive,h,not_true_eq_false,ite_true,ite_false]
    simp only [tail_alive,h,not_false_eq_true,ite_true,ite_false,
      Bool.not_true,Bool.false_and,Bool.false_eq_true,
      Move.rest,Move.no,Move.yes,he.1 _,he.2 _,sub_zero,add_zero,
      adjust,appendYes_eq,ih ht]
    split
    · rfl
    · next hn =>
      rw [post_reject _ _ (put s x.p x.q x.d x.value (x.rp (s.atP x.p)) (x.rq (s.atP x.q)))
          _ _ (by simp only [put]; omega),List.map_nil,List.append_nil]

theorem tailOffer_eq (finish : Next) {q : ℕ} (hq : q.Prime) (a : ℤ)
    (s : Node) (k : ℕ) (z : ℤ) :
    tailRow finish (tailOffer q a).data s k z = loop true finish (tailOffer q a).data s k z :=
  tailRow_eq finish _ (tail_zero hq a) s k z

end Audit.Cpp
