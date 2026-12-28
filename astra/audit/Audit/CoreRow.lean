import Audit.RowAlign
open Finset SemiprimeEgypt
namespace Audit.Cpp
open Exec

/-- C++ coreRow in a functional representation. The local upper bound is
excluded from slack and added back for the pruning decision. -/
def coreRow (q : ℕ) (w : Weights) (finish : Next) :
    List Move → Row → Node → ℕ → ℤ → Paths
  | [],owner,s,k,slack =>
    if alive false s k (slack + fetch owner (s.atP q)) then finish s k else []
  | x::xs,owner,s,k,slack =>
    if alive false s k (slack + fetch owner (s.atP q)) then
      let u := s.atP x.p
      let v := x.rp u
      let no := fetch x.nextP u
      let yes := fetch x.nextP v + w x.p q
      let rest := slack - max no yes
      let skip := coreRow q w finish xs x.nextQ s k (rest + no)
      if s.count + k == 48 then skip else
        skip ++ (coreRow q w finish xs x.nextQ (takeMove x s) k
          (rest + yes + w q x.p)).map (insert x.d)
    else []

theorem core_alive (s : Node) (k : ℕ) (z : ℤ) :
    alive false s k z = true ↔ ¬ (z < 0 ∨ 48 < s.count+k) := by simp [alive]

theorem coreRow_eq (q : ℕ) (w : Weights) (f : Next)
    (xs : List Move) (owner : Row) (s : Node) (k : ℕ) (slack : ℤ)
    (ha : Aligned q w owner xs) (hs : InRange q s) :
    coreRow q w f xs owner s k slack =
      loop false f xs s k (slack + fetch owner (s.atP q)) := by
  induction xs generalizing owner s slack with
  | nil => rfl
  | cons x xs ih =>
    rw [Aligned] at ha
    obtain ⟨hx,hp,rfl,hrow,hcost,hxs⟩ := ha
    have hm := after_move hs hx
    have he : x.rest (s.atP x.p) (s.atP x.q) (slack + fetch x.oldQ (s.atP q)) =
        slack - max (fetch x.nextP (s.atP x.p))
          (fetch x.nextP (x.rp (s.atP x.p)) + w x.p q) := by
      rw [Move.rest,hrow,bump_eq _ _ _ (hs.2 _ hp),hx,Move.rp,after]
      omega
    rw [coreRow,loop]
    split
    · simp only [he,Bool.not_false,Bool.true_and,appendYes_eq,adjust,Bool.false_eq_true,
        ite_false,ih x.nextQ s _ hxs hs,ih x.nextQ (takeMove x s) _ hxs hm.1,
        Move.no,Move.yes,hm.2,hcost]
      split
      · rw [hx]
      · rw [show s.atP q = s.atP x.q by rw [hx]]
        simp only [takeMove,add_assoc,add_left_comm,add_comm]
    · rfl

theorem coreOffer_eq {t q : ℕ} {S : SetN} {s : Node}
    (ht : q < t) (h : Represents S t s) (f : Next) (qs : List ℕ) (a z : ℤ) (k : ℕ) :
    let w := mirror a (balance q a (start t a 0))
    let m := (assemble a w (start t a 0) (blocks qs)).top
    let owner := lookup (assemble a w m (strip q)).top q
    let xs := (coreOffer t q qs a).data
    coreRow q w f xs owner s k (z - fetch owner (s.atP q)) = loop false f xs s k z := by
  dsimp only
  rw [coreRow_eq _ _ _ _ _ _ _ _ (aligned_core ht a qs) (represented_range h ht),sub_add_cancel]

end Audit.Cpp
