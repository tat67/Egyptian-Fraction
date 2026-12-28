import Audit.StarCode
open Finset SemiprimeEgypt
namespace Audit.Exec

/-- In the direct phase the prime demand is a function, zero on unseen primes. -/
structure Tracks (S : SetN) (t : ℕ) (a : Active) : Prop where
  terms : a.ds.toFinset = S
  count : a.count = S.card
  debt : a.debt = need S
  nodup : a.ps.Nodup
  live : a.ps.toFinset = act S t
  rem : ∀ p : ℕ, p.Prime → a.r p = (due S p).val

variable {S B : SetN} {a : Active} {c : Array Bool} {s : Node}
  {cap t q p : ℕ} {b : List ℕ}

theorem track_enter (hc : CacheOK c) (hs : Inside S t) (hr : Represents S cap s)
    (ht : t ≤ cap) : Tracks S t (enter c t s) := by
  have h := hr.shrink ht
  refine ⟨h.terms,h.count,h.debt,(up_nodup c t).filter _,?_,?_⟩
  · change (activeList c t s).toFinset = _
    rw [activeList,List.toFinset_filter,hc.up]
    apply filter_congr
    intro p hp
    simp [h.rem p hp,ZMod.val_eq_zero]
  · intro p hp
    dsimp only [enter]
    split
    · exact h.rem _ (mem_primes.mpr ⟨hp,‹_›⟩)
    · next hn => rw [hs.due hp (le_of_not_gt hn),ZMod.val_zero]

theorem Tracks.mem (h : Tracks S t a) :
    p ∈ a.ps ↔ (p.Prime ∧ p < t) ∧ due S p ≠ 0 := by
  rw [← List.mem_toFinset,h.live,mem_act]

theorem Tracks.nonzero (h : Tracks S t a) (hp : p ∈ a.ps) : a.r p ≠ 0 := by
  obtain ⟨⟨hx,_⟩,hh⟩ := h.mem.mp hp
  rw [h.rem p hx,Ne,ZMod.val_eq_zero]
  exact hh

theorem Tracks.length (h : Tracks S t a) : a.ps.length = (act S t).card := by
  rw [← List.toFinset_card_of_nodup h.nodup,h.live]

theorem Tracks.empty (h : Tracks S t a) : a.ps.isEmpty = true ↔ act S t = ∅ := by
  rw [List.isEmpty_iff,← List.length_eq_zero_iff,h.length,card_eq_zero]

theorem Tracks.room (h : Tracks S t a) : a.room = spare S t := by
  rw [Active.room,h.count,h.length,spare]

theorem Tracks.bound (h : Tracks S t a) : a.bound = last S t := by
  rw [Active.bound,h.debt,h.room,← List.sum_toFinset _ h.nodup,h.live,h.terms]
  rfl

theorem Tracks.stars (h : Tracks S t a) (hc : CacheOK c) (hs : Inside S t)
    (hl : Legal S) (ht : 79 ≤ t) (hz : S.card + (act S t).card = 48) :
    Exact S t (Exec.stars c t a.r a.ps) :=
  stars_ok hc hs hl ht hz h.nodup h.live fun p hp => h.rem p (mem_act.mp hp).1.1

theorem label_const (hb : B ⊆ primes q) (hq : q.Prime) :
    Star.Label B q (fun _ => q) := ⟨hb,fun _ _ => ⟨hq,le_rfl⟩⟩

theorem due_block (hs : Inside S q) (hq : q.Prime) (B : SetN) (p : ℕ) :
    due (S ∪ Star.block B q) p = due S p - total p (nbr (Star.block B q) p) := by
  rw [due,due,resid_union (hs.disjoint B hq),total_nbr]
  rw [sub_eq_add_neg,neg_add]

theorem due_low (hs : Inside S q) (hb : B ⊆ primes q) (hq : q.Prime)
    (hp : p.Prime) (ht : p < q) :
    due (S ∪ Star.block B q) p = if p ∈ B then due S p - (q : ZMod p)⁻¹ else due S p := by
  have he : nbr (Star.block B q) p = if p ∈ B then {q} else ∅ :=
    (label_const hb hq).on_low hp ht
  rw [due_block hs hq,he]
  split <;> simp [total]

theorem due_high (hs : Inside S q) (hb : B ⊆ primes q) (hq : q.Prime) :
    due (S ∪ Star.block B q) q = -total q B := by
  have he : nbr (Star.block B q) q = Star.group B (fun _ => q) q :=
    (label_const hb hq).on_high hq le_rfl
  rw [due_block hs hq,he,hs.due hq le_rfl]
  simp [Star.group]

theorem total_val (hq : q.Prime) (hd : b.Nodup) :
    (total q b.toFinset).val = (b.map (inv q)).sum % q := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [← ZMod.val_natCast,← List.sum_toFinset _ hd,Nat.cast_sum]
  simp [inv,total]

theorem val_neg_mod (hq : q.Prime) (x : ZMod q) :
    (-x).val = (q - x.val) % q := by
  have : NeZero q := ⟨hq.ne_zero⟩
  by_cases he : x = 0
  · simp [he]
  have : NeZero x := ⟨he⟩
  have hh : x.val ≠ 0 := (ZMod.val_eq_zero x).not.mpr he
  rw [ZMod.val_neg_of_ne_zero,Nat.mod_eq_of_lt (by have := hq.pos; omega)]

theorem Tracks.update (h : Tracks S t a) (hs : Inside S q) (hb : b.toFinset ⊆ primes q)
    (hq : q.Prime) (hd : b.Nodup) (hp : p.Prime) :
    Exec.update a.r q b p = (due (S ∪ Star.block b.toFinset q) p).val := by
  rw [Exec.update]
  by_cases he : p = q
  · subst p
    rw [ite_eq_left rfl,due_high hs hb hq,val_neg_mod hq,total_val hq hd]
  rw [ite_eq_right he,h.rem p hp]
  by_cases hl : p < q
  · simp only [due_low hs hb hq hp hl,List.mem_toFinset]
    split
    · rw [idx_sub hp _ (inv_lt hp q) (inv_eq hp hq he)]
      rfl
    · rfl
  have hn : p ∉ b := fun h' => hl (mem_primes.mp (hb (List.mem_toFinset.mpr h'))).2
  rw [ite_eq_right hn,hs.due hp (by omega),(hs.block hb hq).due hp (by omega)]

end Audit.Exec
