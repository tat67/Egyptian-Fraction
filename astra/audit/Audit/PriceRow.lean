import Audit.Tail
open Finset SemiprimeEgypt
namespace Audit.Cpp
open Exec

/-- In coreRow the local row for q is held outside slack. The executable
keeps the sum. Here the p-row is expanded with C++'s explicit max. -/
theorem core_deltas {p q u : ℕ} (v : ℕ) (hu : u < p) (slack a : ℤ)
    (m : Sheet) (w : Weights) (hw : w p q + w q p = score a (p*q)) :
    let x := mkMove a w m p q
    let z := slack + fetch x.oldQ v
    let no := fetch x.nextP u
    let yes := fetch x.nextP (x.rp u) + w p q
    let rest := slack - max no yes
    x.rest u v z = rest ∧
    x.no u v rest = rest + no + fetch x.nextQ v ∧
    x.yes (x.rp u) (x.rq v) rest = rest + yes + w q p + fetch x.nextQ (x.rq v) := by
  dsimp only [mkMove, Move.rest, Move.no, Move.yes, Move.rp, Move.rq,after,liftRow]
  rw [bump_eq _ _ _ hu]
  exact ⟨by omega,rfl,by omega⟩

theorem core_mirror {p q u : ℕ} (v : ℕ) (hu : u < p) (hp : p < q)
    (slack a : ℤ) (m w : Sheet) :
    let x := mkMove a (mirror a w) m p q
    let z := slack + fetch x.oldQ v
    let no := fetch x.nextP u
    let yes := fetch x.nextP (x.rp u) + mirror a w p q
    let rest := slack - max no yes
    x.rest u v z = rest ∧
    x.no u v rest = rest + no + fetch x.nextQ v ∧
    x.yes (x.rp u) (x.rq v) rest =
      rest + yes + mirror a w q p + fetch x.nextQ (x.rq v) :=
  core_deltas v hu slack a m _ (mirror_eq a w hp)

def Quiet (r : Row) : Prop := ∀ u, fetch r u = 0
def HighZero (x : Move) : Prop := Quiet x.oldQ ∧ Quiet x.nextQ

theorem zero_outside (r : Row) (i : ℕ) (h : ¬ i < r.size) : fetch r i = 0 := by
  simp [fetch,Exec.read,Array.getD,h]

theorem quiet_base {q : ℕ} (hq : q.Prime) (a : ℤ) :
    Quiet (lookup (start (q+1) a q) q) := by
  rw [lookup,start,read_tab _ _ (Nat.lt_succ_self q),ite_eq_left hq,boundary,ite_eq_left rfl]
  intro u
  by_cases hh : u < q
  · exact read_const _ _ hh
  · exact zero_outside _ _ (by simpa using hh)

theorem quiet_lift {p q : ℕ} (hp : p < q) (a : ℤ) {m : Sheet}
    (h : Quiet (lookup m q)) : Quiet (liftRow (allLow a) m q p) := by
  intro u
  by_cases hh : u < q
  · rw [liftRow,bump_eq _ _ _ hh,h,h,allLow,ite_eq_right (not_lt_of_ge hp.le)]
    simp
  · exact zero_outside _ _ (by simpa [liftRow,bump] using hh)

theorem quiet_packet (a : ℤ) {q : ℕ} (hq : q.Prime) (es : List Edge)
    (he : ∀ e ∈ es, e.1 < q ∧ e.2 = q) :
    let b := assemble a (allLow a) (start (q+1) a q) es
    q < b.top.size ∧ Quiet (lookup b.top q) ∧ ∀ x ∈ b.data, HighZero x := by
  induction es with
  | nil => exact ⟨by simp [assemble,start],quiet_base hq a,by simp [assemble]⟩
  | cons e es ih =>
    obtain ⟨p,r⟩ := e
    have hp : p < q ∧ r = q := he _ List.mem_cons_self
    obtain ⟨hp,rfl⟩ := hp
    obtain ⟨hsize,hzero,hold⟩ := ih (fun u hu => he u (List.mem_cons_of_mem _ hu))
    have hnow := quiet_lift hp a hzero
    simp only [assemble,grow_size]
    refine ⟨hsize,?_,?_⟩
    · rw [read_grow _ hsize,ite_eq_left rfl]
      exact hnow
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨hnow,hzero⟩
      · exact hold _ hx

theorem tail_zero {q : ℕ} (hq : q.Prime) (a : ℤ) :
    ∀ x ∈ (tailOffer q a).data, HighZero x :=
  (quiet_packet a hq (strip q)
    (fun _ he => ⟨(mem_primes.mp (mem_strip.mp he).1).2,(mem_strip.mp he).2⟩)).2.2

end Audit.Cpp

