import Audit.State
import Audit.Grow

open Finset SemiprimeEgypt
namespace Audit.Exec

/-- At a branch the two incident columns change, and all other rows stay fixed. -/
structure Move where
  p : ℕ
  q : ℕ
  d : ℕ
  value : ℤ
  cost : ℤ
  ip : ℕ
  iq : ℕ
  oldP : Row
  oldQ : Row
  nextP : Row
  nextQ : Row
deriving Inhabited

def mkMove (a : ℤ) (w : ℕ → ℕ → ℤ) (m : Sheet) (p q : ℕ) : Move :=
  ⟨p,q,p*q,upper (p*q),score a (p*q),inv p q,inv q p,liftRow w m p q,liftRow w m q p,
   lookup m p,lookup m q⟩

@[inline] def Move.rest (x : Move) (u v : ℕ) (z : ℤ) :=
  z - fetch x.oldP u - fetch x.oldQ v

@[inline] def Move.no (x : Move) (u v : ℕ) (rest : ℤ) :=
  rest + fetch x.nextP u + fetch x.nextQ v

@[inline] def Move.yes (x : Move) (u v : ℕ) (rest : ℤ) :=
  rest + fetch x.nextP u + fetch x.nextQ v + x.cost

@[inline] def Move.rp (x : Move) (u : ℕ) := after x.p x.ip u
@[inline] def Move.rq (x : Move) (v : ℕ) := after x.q x.iq v

variable {S F P : SetN} {p q t k : ℕ} {s : Node} {m : Sheet} {a : ℤ} {w : ℕ → ℕ → ℤ}

theorem change (hg : GoodEdge t p q) (hs : Represents S t s) (hm : t ≤ m.size)
    (a : ℤ) (w : ℕ → ℕ → ℤ) :
    let x := mkMove a w m p q
    let u := s.atP p
    let v := s.atP q
    let z := amount a t (grow w m p q) S
    x.rest u v z = a*(48-(S.card:ℤ))-need S +
      ∑ j ∈ ((primes t).erase p).erase q, level m S j := by
  have hi : ∑ j ∈ ((primes t).erase p).erase q, level (grow w m p q) S j =
      ∑ j ∈ ((primes t).erase p).erase q, level m S j := by
    apply sum_congr rfl
    intro j hj
    have hv := mem_of_mem_erase (mem_of_mem_erase hj)
    rw [level,read_grow w ((mem_primes.mp hv).2.trans_le hm),
      ite_eq_right (ne_of_mem_erase hj).symm,
      ite_eq_right (ne_of_mem_erase (mem_of_mem_erase hj)).symm]
    rfl
  have hq' : q ∈ (primes t).erase p := mem_erase.mpr ⟨hg.2.2.1.ne',hg.mem₂⟩
  have l1 : level (grow w m p q) S p = fetch (liftRow w m p q) (s.atP p) := by
    rw [level,read_grow w ((mem_primes.mp hg.mem₁).2.trans_le hm),
      ite_eq_right hg.2.2.1.ne',ite_eq_left rfl,hs.rem p hg.mem₁]
  have l2 : level (grow w m p q) S q = fetch (liftRow w m q p) (s.atP q) := by
    rw [level,read_grow w (hg.2.2.2.trans_le hm),ite_eq_left rfl,hs.rem q hg.mem₂]
  dsimp only [amount,Move.rest,mkMove]
  rw [← sum_erase_add _ _ hg.mem₁, ← sum_erase_add _ _ hq',hi,l1,l2]
  omega

theorem skip_amount (hg : GoodEdge t p q) (hs : Represents S t s) (hm : t ≤ m.size)
    (a : ℤ) (w : ℕ → ℕ → ℤ) :
    let x := mkMove a w m p q
    let u := s.atP p
    let v := s.atP q
    let z := amount a t (grow w m p q) S
    x.no u v (x.rest u v z) = amount a t m S := by
  have hh := change hg hs hm a w
  dsimp only at hh ⊢
  rw [hh,amount,← sum_erase_add _ _ hg.mem₁,← sum_erase_add _ _ (show q ∈
    (primes t).erase p from mem_erase.mpr ⟨hg.2.2.1.ne',hg.mem₂⟩)]
  simp only [Move.no,mkMove,hs.rem _ hg.mem₁,hs.rem _ hg.mem₂,level]
  omega

theorem take_amount (hg : GoodEdge t p q) (hs : Represents S t s) (hm : t ≤ m.size)
    (hd : p*q ∉ S) (a : ℤ) (w : ℕ → ℕ → ℤ) :
    let x := mkMove a w m p q
    let u := s.atP p
    let v := s.atP q
    let z := amount a t (grow w m p q) S
    x.yes (x.rp u) (x.rq v) (x.rest u v z) = amount a t m (insert (p*q) S) := by
  have hh := change hg hs hm a w
  have he : ∑ j ∈ ((primes t).erase p).erase q, level m (insert (p*q) S) j =
      ∑ j ∈ ((primes t).erase p).erase q, level m S j := by
    apply sum_congr rfl
    intro j hj
    have hv := (mem_primes.mp (mem_of_mem_erase (mem_of_mem_erase hj))).1
    rw [level,due_take_other hg.1 hg.2.1 hv (ne_of_mem_erase (mem_of_mem_erase hj))
      (ne_of_mem_erase hj) hd]
    rfl
  dsimp only at hh ⊢
  rw [hh,amount,← sum_erase_add _ _ hg.mem₁,← sum_erase_add _ _ (show q ∈
    (primes t).erase p from mem_erase.mpr ⟨hg.2.2.1.ne',hg.mem₂⟩),he]
  dsimp only [Move.yes,Move.rp,Move.rq,mkMove]
  rw [hs.advance hg.mem₁ hg.mem₂ hg.2.2.1.ne,hs.advance hg.mem₂ hg.mem₁ hg.2.2.1.ne',
    take_need hd, card_insert_of_notMem hd]
  simp only [level,due_take_left hg.1.pos hd,due_take_right hg.2.1.pos hd,score]
  push_cast
  ring

def countCost (S P : SetN) := (live S P).card

theorem count_sum (S P : SetN) :
    countCost S P = ∑ i ∈ P, if due S i = 0 then 0 else (1:ℕ) := by
  rw [countCost,live,card_eq_sum_ones, sum_filter]
  simp

@[inline] def adjust (mode : Bool) (k old new : ℕ) :=
  if mode then k + flag new - flag old else k

theorem charge (hg : GoodEdge t p q) (hs : Represents S t s)
    (hd : p*q ∉ S) (hv : P ⊆ primes t) (hq : q ∉ P) {mode : Bool}
    (hp : p ∈ P ↔ mode = true) :
    adjust mode (countCost S P) (s.atP p) (after p (inv p q) (s.atP p)) =
      countCost (insert (p*q) S) P := by
  have hdiff : ∀ i ∈ P, i ≠ p → due (insert (p*q) S) i = due S i :=
    fun i hi hin => due_take_other hg.1 hg.2.1 (mem_primes.mp (hv hi)).1
      hin (fun e => hq (e ▸ hi)) hd
  rw [adjust]
  split
  · next h =>
    have hpi := hp.mpr h
    have he : ∑ j ∈ P.erase p, (if due (insert (p*q) S) j = 0 then 0 else (1:ℕ)) =
        ∑ j ∈ P.erase p, (if due S j = 0 then 0 else (1:ℕ)) :=
      sum_congr rfl fun i hi => by rw [hdiff i (mem_of_mem_erase hi) (ne_of_mem_erase hi)]
    rw [count_sum,count_sum,← sum_erase_add _ (fun i => if due S i = 0 then 0 else (1:ℕ)) hpi,
      ← sum_erase_add _ (fun i => if due (insert (p*q) S) i = 0 then 0 else (1:ℕ)) hpi,
      he,due_take_left hg.1.pos hd,hs.advance hg.mem₁ hg.mem₂ hg.2.2.1.ne,hs.flag hg.mem₁]
    simp only [flag,ZMod.val_eq_zero]
    omega
  · next h =>
      rw [count_sum,count_sum]
      exact sum_congr rfl fun i hi => by rw [hdiff i hi (fun e => h (hp.mp (e ▸ hi)))]

end Audit.Exec
