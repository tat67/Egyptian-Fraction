import Audit.VisitGuard
open Finset SemiprimeEgypt
namespace Audit.Cpp
open Exec

/-- Result of choosing a nonempty row and continuing with the Lean direct solver. -/
def visitChild (a : Active) (c : Array Bool) (k q : ℕ) (b : List ℕ) :=
  (direct c k (q+1) (evolve a q b)).map (blockOf b q ∪ ·)

def deliver (a : Active) (c : Array Bool) (k q : ℕ) (b : List ℕ) : Paths :=
  if b.isEmpty then [] else visitChild a c k q b

/-- The test before the recursive direct call in the C++ visitor. -/
def sendRow (a : Active) (c : Array Bool) (k q : ℕ) (b : List ℕ) : Paths :=
  if (evolve a q b).debt < -48 then [] else
  if (evolve a q b).count ≠ a.count ∧ flag (update a.r q b q) ≤ a.room - chargeList q a.r b
  then visitChild a c k q b else []

variable {S : SetN} {t q k : ℕ} {a : Active} {b : List ℕ} {c : Array Bool}

theorem send_eq (h : Tracks S t a) (hs : Inside S t) (hc : CacheOK c)
    (ht : t ≤ q) (hq : q.Prime) (hroom : a.count + a.ps.length ≤ 48)
    (hb : b ∈ frugal q a.r (a.pool c q) a.room) :
    sendRow a c k q b = deliver a c k q b := by
  by_cases hn : b = []
  · simp [hn,sendRow,deliver,evolve]
  have hmem : b ∈ candidates a c q := List.mem_filter.mpr ⟨hb,by simpa⟩
  have hm : (evolve a q b).count ≠ a.count := by simp [evolve,hn]
  simp only [sendRow,deliver,show b.isEmpty = false by simpa, Bool.false_eq_true,
    ite_false,visit_spare h hs hc ht hq hroom hmem]
  split
  · next he => rw [visitChild,impossible_child _ _ _ _ (Or.inr he),List.map_nil]
  split
  · rfl
  · next he =>
    have hgt : 48 < (evolve a q b).count + (evolve a q b).ps.length :=
      Nat.lt_of_not_ge (fun u => he ⟨hm,u⟩)
    rw [visitChild,impossible_child _ _ _ _ (Or.inl hgt),List.map_nil]

def cut (a : Active) (q : ℕ) (b : List ℕ) : Bool :=
  decide (48 ≤ (evolve a q b).count ∨ (evolve a q b).debt < -48)

/-- The loop starts with the first remaining index. A take extends the prefix
and finishes its recursion before trying the next starting index. -/
def more (a : Active) (q : ℕ) (give : List ℕ → Paths) :
    List ℕ → List ℕ → ℕ → Paths
  | [],_,_ => []
  | p::xs,b,w =>
    if cut a q b then [] else
    if a.r p = 0 ∧ w < 2 then [] else
    let cost := spend p q (a.r p)
    if cost ≤ w then
      (give (b++[p]) ++ more a q give xs (b++[p]) (w-cost)) ++ more a q give xs b w
    else more a q give xs b w

theorem stopped (a : Active) (q : ℕ) (g : List ℕ → Paths) (l b : List ℕ) (w : ℕ)
    (he : cut a q b = true) : more a q g l b w = [] := by
  cases l <;> simp [more,he]

def Dead (a : Active) (q : ℕ) (g : List ℕ → Paths) : Prop :=
  ∀ b s, cut a q b = true → s ≠ [] → g (b++s) = []

theorem deliver_dead (a : Active) (c : Array Bool) (k q : ℕ) : Dead a q (deliver a c k q) := by
  intro b s he hn
  have hu := visit_cut a q b s hn (of_decide_eq_true he)
  simp [deliver,visitChild,impossible_child c k (q+1) _ hu]

theorem scan_perm (a : Active) (q : ℕ) (g : List ℕ → Paths) (hd : Dead a q g)
    (l b : List ℕ) (w : ℕ) :
    (g b ++ more a q g l b w).Perm
      ((frugal q a.r l w).flatMap fun d => g (b++d)) := by
  induction l generalizing b w with
  | nil => simp [more,frugal]
  | cons p xs ih =>
    rw [frugal]
    split
    · next he => simp [more,he]
    next hz =>
      dsimp only
      split
      · next he =>
        rw [List.flatMap_append,List.flatMap_map]
        by_cases hcut : cut a q b = true
        · have hn : ((frugal q a.r xs (w-spend p q (a.r p))).flatMap
              (fun d => g (b ++ p::d))) = [] :=
            List.flatMap_eq_nil_iff.mpr fun d _ => hd b (p::d) hcut (by simp)
          rw [hn,List.append_nil,stopped _ _ _ _ _ _ hcut]
          simpa only [stopped _ _ _ _ _ _ hcut] using ih b w
        · rw [more,ite_eq_right hcut,ite_eq_right hz]
          dsimp only
          rw [ite_eq_left he]
          have ht := ih (b++[p]) (w-spend p q (a.r p))
          simp only [List.append_assoc,List.singleton_append] at ht
          refine (List.Perm.append_left (g b) List.perm_append_comm).trans ?_
          rw [← List.append_assoc]
          exact (ih b w).append ht
      · next hn =>
        by_cases hcut : cut a q b = true
        · rw [stopped _ _ _ _ _ _ hcut]
          simpa only [stopped _ _ _ _ _ _ hcut] using ih b w
        rw [more,ite_eq_right hcut,ite_eq_right hz]
        dsimp only
        rw [ite_eq_right hn]
        exact ih b w

def visit (a : Active) (c : Array Bool) (k q : ℕ) : Paths :=
  more a q (sendRow a c k q) (a.pool c q) [] a.room

theorem send_dead (a : Active) (c : Array Bool) (k q : ℕ) : Dead a q (sendRow a c k q) := by
  intro b s he hn
  have hu := visit_cut a q b s hn (of_decide_eq_true he)
  simp [sendRow,visitChild,impossible_child c k (q+1) _ hu]

theorem flatten_nonempty (a : Active) (c : Array Bool) (k q : ℕ) (xs : List (List ℕ)) :
    xs.flatMap (deliver a c k q) =
      (xs.filter (fun d => !d.isEmpty)).flatMap (visitChild a c k q) := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    cases d <;> simp [deliver,ih]
    
/-- The C++ visitor in prefix order, with the early tests, followed by the same
Lean continuation, gives exactly the multiset of results of the executable row. -/
theorem visit_perm (h : Tracks S t a) (hs : Inside S t) (hc : CacheOK c)
    (ht : t ≤ q) (hq : q.Prime) (hroom : a.count + a.ps.length ≤ 48) (k : ℕ) :
    (visit a c k q).Perm ((candidates a c q).flatMap (visitChild a c k q)) := by
  have e := scan_perm a q _ (send_dead a c k q) (a.pool c q) [] a.room
  have h0 : sendRow a c k q [] = [] := by simp [sendRow,evolve]
  simp only [h0,List.nil_append] at e
  have hh : (frugal q a.r (a.pool c q) a.room).flatMap (sendRow a c k q) =
      (frugal q a.r (a.pool c q) a.room).flatMap (deliver a c k q) :=
    List.flatMap_congr fun _ hh => send_eq h hs hc ht hq hroom hh
  rw [hh,flatten_nonempty] at e
  exact e

end Audit.Cpp
