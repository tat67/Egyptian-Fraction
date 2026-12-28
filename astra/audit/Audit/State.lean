import Audit.Tables

open Finset SemiprimeEgypt
namespace Audit.Exec

structure Node where
  ds : List ℕ
  count : ℕ
  debt : ℤ
  rem : Array ℕ
deriving Inhabited

@[inline] def Node.atP (s : Node) (p : ℕ) := read s.rem p 0

structure Represents (S : SetN) (t : ℕ) (s : Node) : Prop where
  length : t ≤ s.rem.size
  terms : s.ds.toFinset = S
  count : s.count = S.card
  debt : s.debt = need S
  rem : ∀ p ∈ primes t, s.atP p = (due S p).val

def seed (t : ℕ) : Node := ⟨[],0,U,Array.replicate t 0⟩

def expand (s : Node) (t : ℕ) : Node :=
  {s with rem := s.rem ++ Array.replicate (t - s.rem.size) 0}

@[inline] def after (m v r : ℕ) := (r + m - v) % m

@[inline] def put (s : Node) (p q d : ℕ) (value : ℤ) (u v : ℕ) : Node :=
  ⟨d :: s.ds,s.count+1,s.debt-value,(s.rem.setIfInBounds p u).setIfInBounds q v⟩

def useEdge (s : Node) (p q : ℕ) : Node :=
  put s p q (p*q) (upper (p*q))
    (after p (inv p q) (s.atP p)) (after q (inv q p) (s.atP q))

variable {S : SetN} {p q t n : ℕ} {s : Node}

theorem seed_ok (t : ℕ) : Represents ∅ t (seed t) := by
  refine ⟨by simp [seed],by simp [seed],by simp [seed],by simp [seed,need],?_⟩
  intro i hi
  simp [seed, Node.atP,read_const _ _ (mem_primes.mp hi).2,due,resid]

theorem Represents.expand (h : Represents S t s) (hs : Inside S t) (he : s.rem.size = t)
    (hn : t ≤ n) : Represents S n (Exec.expand s n) := by
  have hl : (Exec.expand s n).rem.size = n := by
    simp [Exec.expand,he,Nat.add_sub_of_le hn]
  refine ⟨hl.ge,h.terms,h.count,h.debt,?_⟩
  intro i hi
  obtain ⟨hp,hit⟩ := mem_primes.mp hi
  rw [Node.atP,read_inside _ _ _ (hit.trans_le hl.ge)]
  by_cases hh : i < t
  · have hi' := h.rem i (mem_primes.mpr ⟨hp,hh⟩)
    rw [Node.atP,read_inside _ _ _ (by omega)] at hi'
    unfold Exec.expand
    simp only [Array.getElem_append_left (by omega : i < s.rem.size)]
    exact hi'
  · unfold Exec.expand
    simp only [Array.getElem_append_right (by omega : s.rem.size ≤ i), Array.getElem_replicate,
      hs.due hp (le_of_not_gt hh),ZMod.val_zero]

theorem Represents.shrink (h : Represents S t s) (hn : n ≤ t) : Represents S n s :=
  ⟨hn.trans h.length,h.terms,h.count,h.debt,fun i hi =>
    h.rem i (mem_primes.mpr ⟨(mem_primes.mp hi).1,(mem_primes.mp hi).2.trans_le hn⟩)⟩

theorem Represents.advance (h : Represents S t s) (hp : p ∈ primes t)
    (hq : q ∈ primes t) (hne : p ≠ q) :
    after p (inv p q) (s.atP p) = (due S p - (q : ZMod p)⁻¹).val := by
  have h1 := (mem_primes.mp hp).1
  have h2 := (mem_primes.mp hq).1
  rw [after,h.rem p hp,idx_sub h1 _ (inv_lt h1 q) (inv_eq h1 h2 hne)]

theorem Represents.take (h : Represents S t s) (hp : p ∈ primes t)
    (hq : q ∈ primes t) (hne : p ≠ q) (hd : p*q ∉ S) :
    Represents (insert (p*q) S) t (useEdge s p q) := by
  obtain ⟨hip,hlt⟩ := mem_primes.mp hp
  obtain ⟨hjp,hgt⟩ := mem_primes.mp hq
  refine ⟨by simpa only [useEdge,put,Array.size_setIfInBounds] using h.length,
    by simp [useEdge,put,h.terms], by simp [useEdge,put,h.count,hd],
    by simp only [useEdge,put,h.debt,take_need hd],?_⟩
  intro i hi
  obtain ⟨hr,hit⟩ := mem_primes.mp hi
  have hv := hit.trans_le h.length
  rw [useEdge,Node.atP,put]
  simp only [read_set _ _ (by simpa using hv : i < (s.rem.setIfInBounds p
      (after p (inv p q) (s.atP p))).size),read_set _ _ hv]
  by_cases a : q = i
  · subst i
    rw [ite_eq_left rfl,due_take_right hjp.pos hd,h.advance hq hp hne.symm]
  rw [ite_eq_right a]
  by_cases b : p = i
  · subst i
    rw [ite_eq_left rfl,due_take_left hip.pos hd,h.advance hp hq hne]
  rw [ite_eq_right b,due_take_other hip hjp hr (Ne.symm b) (Ne.symm a) hd]
  exact h.rem _ hi

def flag (i : ℕ) := if i = 0 then 0 else 1

theorem Represents.flag (h : Represents S t s) (hp : p ∈ primes t) :
    Exec.flag (s.atP p) = if due S p = 0 then 0 else 1 := by
  simp [Exec.flag,h.rem p hp,ZMod.val_eq_zero]

end Audit.Exec
