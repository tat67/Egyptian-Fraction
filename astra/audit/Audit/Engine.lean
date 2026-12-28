import Audit.Packet

open Finset SemiprimeEgypt
namespace Audit.Exec

abbrev Next := Node → ℕ → Paths

@[inline] def alive (mode : Bool) (s : Node) (k : ℕ) (z : ℤ) : Bool :=
  decide (0 ≤ z) && decide (s.count+k ≤ 48) && (!mode || decide (-48 ≤ s.debt))

@[inline] def appendYes (d : ℕ) (no yes : Paths) : Paths :=
  match yes with
  | [] => no
  | _::_ => no ++ yes.map (insert d)

theorem appendYes_eq (d : ℕ) (no yes : Paths) :
    appendYes d no yes = no ++ yes.map (insert d) := by cases yes <;> simp [appendYes]

/-- One precomputed row with a continuously updated slack and active count. -/
def loop (mode : Bool) (finish : Next) : List Move → Node → ℕ → ℤ → Paths
  | [],s,k,z => if alive mode s k z then finish s k else []
  | x::xs,s,k,z =>
    if alive mode s k z then
      let u := s.atP x.p
      let v := s.atP x.q
      let rest := x.rest u v z
      let no := loop mode finish xs s k (x.no u v rest)
      if !mode && s.count+k == 48 then no else
        let r := x.rp u
        let l := x.rq v
        let newK := adjust mode k u r
        let y := put s x.p x.q x.d x.value r l
        appendYes x.d no (loop mode finish xs y newK (x.yes r l rest))
    else []

variable {cap t p q : ℕ} {F P S W : SetN} {mode : Bool} {s : Node}
  {es : List Edge} {a : ℤ} {w : Weights} {m : Sheet} {finish : Next}

def NextOK (cap t : ℕ) (F P : SetN) (finish : Next) : Prop :=
  ∀ T u, Ready cap t F T u → ExactAt T t F (finish u (countCost T P))

theorem pass (ht : 0 < t) (hd : Ready cap t F S s)
    (hP : P ⊆ primes t) (hp : Sealed P F) (hm : Valid t F a w m)
    (h : Ext S W) (hw : OpenAt t F W) :
    alive mode s (countCost S P) (amount a t m S) = true := by
  have hh := h.term_bound (P := P) (fun _ hi => (mem_primes.mp (hP hi)).1) (hw.sealed hP hp)
  have he : 0 ≤ amount a t m S := hm.upper ht h hw
  simp [alive,he,hd.rep.count,hd.rep.debt,countCost,hh,h.need.1]

theorem reject (ht : 0 < t) (hd : Ready cap t F S s) (hP : P ⊆ primes t)
    (hp : Sealed P F) (hm : Valid t F a w m)
    (hh : ¬ alive mode s (countCost S P) (amount a t m S) = true) :
    ExactAt S t F [] :=
  ⟨by simp,fun _ => ⟨fun h => by contradiction,
    fun ⟨h,hw⟩ => (hh (pass ht hd hP hp hm h hw)).elim⟩⟩

theorem skip_full {l : Paths} (hw : Window t P false F ((p,q)::es)) (hc : S.card + countCost S P = 48)
    (hs : ExactAt S t (covered F es) l) : ExactAt S t (covered F ((p,q)::es)) l := by
  refine ⟨hs.raw,fun V => ?_⟩
  rw [hs.spec]
  apply and_congr_right
  intro he
  refine ⟨fun h => h.mono (subset_insert _ _),fun h => ?_⟩
  have hv := h.skip (hw.full hc he h)
  rw [covered, ← show endpoint (p,q) = p*q by rfl,erase_insert hw.head] at hv
  exact hv

set_option maxHeartbeats 900000 in
theorem loop_ok (ht : 0 < t) (hd : Ready cap t (covered F es) S s)
    (hh : Window t P mode F es) (hm : Valid t F a w m) (hw : Conserves a w es)
    (hn : NextOK cap t F P finish) :
    ExactAt S t (covered F es)
      (loop mode finish (assemble a w m es).data s (countCost S P)
        (amount a t (assemble a w m es).top S)) := by
  induction es generalizing S s with
  | nil =>
    change ExactAt S t F (loop mode finish [] s _ (amount a t m S))
    rw [loop]
    split
    · exact hn S s hd
    · next h => exact reject ht hd hh.low hh.sealed hm h
  | cons e es ih =>
    obtain ⟨p,q⟩ := e
    have he : GoodEdge t p q := hh.shape _ List.mem_cons_self
    have hg := assemble_ok hm hh.tail hw.tail
    let b := assemble a w m es
    change ExactAt _ _ _ (loop mode finish (mkMove a w b.top p q :: b.data)
      _ _ (amount a t (grow w b.top p q) S))
    rw [loop]
    split
    · have hno := ih hd.down hh.next hw.tail
      dsimp only
      have hx := skip_amount he hd.here hg.size a w
      have hy := take_amount he hd.here hg.size hd.missing a w
      dsimp only [mkMove,b] at hx hy ⊢
      split
      · next hc =>
        have hc' : mode = false ∧ S.card + countCost S P = 48 := by
          simpa only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,hd.rep.count] using hc
        rw [hx]
        have hfalse := hc'.1
        subst mode
        exact skip_full hh hc'.2 hno
      · rw [appendYes_eq,hx,hy]
        have h1 := charge he hd.here hd.missing hh.low (hh.high _ List.mem_cons_self)
          (hh.charged _ List.mem_cons_self)
        change ExactAt _ _ _ (_ ++ (loop mode finish b.data (useEdge s p q)
          (adjust mode (countCost S P) (s.atP p) (after p (inv p q) (s.atP p)))
          (amount a t b.top (insert (p*q) S))).map (insert (p*q)))
        rw [h1]
        have hyes := ih (hd.take hh.toPieces) hh.next hw.tail
        exact hno.join hyes he.internal hh.head hd.missing
    · next h => exact reject ht hd hh.low hh.sealed (assemble_ok hm hh.toPieces hw) h

end Audit.Exec
