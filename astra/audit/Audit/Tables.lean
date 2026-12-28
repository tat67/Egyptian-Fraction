import Audit.Sequence

open Finset SemiprimeEgypt

namespace Audit.Exec

abbrev Row := Array ℤ
abbrev Sheet := Array Row
abbrev Edge := ℕ × ℕ

@[inline] def read {α : Type} (a : Array α) (i : ℕ) (z : α) := a.getD i z

theorem read_inside {α : Type} (a : Array α) (i : ℕ) (z : α) (h : i < a.size) :
    read a i z = a[i] := by
  simp only [read,Array.getD,dite_eq_left h]
  rfl

theorem read_tab {α : Type} {i n : ℕ} (f : Fin n → α) (z : α) (h : i < n) :
    read (Array.ofFn f) i z = f ⟨i,h⟩ := by
  rw [read_inside _ _ _ (by simpa using h),Array.getElem_ofFn]

theorem read_set {α : Type} {a : Array α} {i j : ℕ} (x z : α)
    (hj : j < a.size) :
    read (a.setIfInBounds i x) j z = if i=j then x else read a j z := by
  rw [read_inside _ _ _ (by simpa using hj),Array.getElem_setIfInBounds hj,read_inside a j z hj]

theorem read_const {α : Type} {i n : ℕ} (x z : α) (h : i < n) :
    read (Array.replicate n x) i z = x := by
  rw [read_inside _ _ _ (by simpa using h),Array.getElem_replicate]

@[inline] def fetch (r : Row) (i : ℕ) := read r i 0
@[inline] def lookup (m : Sheet) (p : ℕ) := read m p #[]
def inv (p q : ℕ) := ((q : ZMod p)⁻¹).val

theorem inv_lt {p : ℕ} (hp : p.Prime) (q : ℕ) : inv p q < p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ZMod.val_lt _

theorem inv_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    q * inv p q % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have he : ((q * inv p q : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul,inv,ZMod.natCast_zmod_val,mul_inv_cancel₀ (cast_ne hp hq hne.symm)]
  rw [← ZMod.val_natCast, he]
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  exact ZMod.val_one p

def bump (p v : ℕ) (w : ℤ) (r : Row) : Row :=
  Array.ofFn fun i : Fin p => extendCell p v w (fetch r) i.val

theorem bump_eq {p i : ℕ} (v : ℕ) (w : ℤ) (r : Row) (hi : i < p) :
    fetch (bump p v w r) i = max (fetch r i) (fetch r ((i+p-v)%p)+w) := by
  unfold fetch bump
  rw [read_tab _ _ hi]
  rfl

def zone (t p : ℕ) (F : SetN) (q : ℕ) :=
  q.Prime ∧ q ≠ p ∧ (p*q ∈ F ∨ t ≤ q)

structure Valid (t : ℕ) (F : SetN) (a : ℤ) (w : ℕ → ℕ → ℤ) (m : Sheet) : Prop where
  size : t ≤ m.size
  positive : 0 ≤ a
  cutoff : (upper (t*t) : ℤ) ≤ a
  split : ∀ p ∈ primes t, ∀ q ∈ primes t, p < q → p*q ∈ F →
    w p q + w q p = score a (p*q)
  span : ∀ p ∈ primes t, (lookup m p).size = p
  pressure : ∀ p ∈ primes t,
    Pot p (zone t p F) (share t a w p) (fetch (lookup m p))

variable {t p q : ℕ} {F : SetN} {a : ℤ} {w : ℕ → ℕ → ℤ} {m : Sheet}

def Valid.plan (h : Valid t F a w m) : Plan t F :=
  ⟨a,w,fun p => fetch (lookup m p),h.positive,h.cutoff,h.split,h.pressure⟩

theorem Valid.upper (h : Valid t F a w m) (ht : 0 < t)
    {S W : SetN} (he : Ext S W) (hw : OpenAt t F W) :
    0 ≤ a*(48 - (S.card : ℤ)) - need S + ∑ p ∈ primes t, fetch (lookup m p) (due S p).val :=
  h.plan.sound ht he hw

def base (a : ℤ) (p : ℕ) : Row := Array.ofFn fun r : Fin p => cell (score a (p*503)) r.val

def sweep (a : ℤ) (p : ℕ) : List ℕ → Row
  | [] => base a p
  | q::qs => bump p (inv p q) (score a (p*q)) (sweep a p qs)

theorem sweep_size (a : ℤ) (p : ℕ) (xs : List ℕ) : (sweep a p xs).size = p := by
  cases xs <;> simp [sweep,base,bump]

theorem sweep_ok {xs : List ℕ} (hp : p.Prime)
    (ha : (upper (2*503) : ℤ) ≤ a) (hx : ∀ q ∈ xs, q.Prime ∧ p < q) :
    Pot p (fun q => q ∈ xs ∨ 503 ≤ q) (fun q => score a (p*q)) (fetch (sweep a p xs)) := by
  induction xs with
  | nil =>
    have hh : score a (p*503) ≤ 0 := by
      have := upper_anti (by decide : 0 < 2*503) (Nat.mul_le_mul_right 503 hp.two_le)
      unfold score; omega
    apply (pot_tail (Nat.mul_pos hp.pos (by decide)) hh).weaken _ _ _ hp
    · simp
    · exact fun _ _ => le_rfl
    · intro i hi
      simp only [sweep,base,fetch]
      rw [read_tab _ _ hi]
  | cons j xs ih =>
    have hh := hx j List.mem_cons_self
    have h := ih fun i hi => hx i (List.mem_cons_of_mem _ hi)
    simp only [List.mem_cons,or_assoc,sweep]
    exact h.transition hp (inv_lt hp j) (inv_eq hp hh.1 hh.2.ne) fun _ hi =>
      le_of_eq (bump_eq _ _ _ hi).symm

def suffixList (t : ℕ) := (desc 503).reverse.filter fun q => decide (t ≤ q)

theorem mem_suffix {i : ℕ} : i ∈ suffixList t ↔ i.Prime ∧ i < 503 ∧ t ≤ i := by
  simp [suffixList,and_assoc]

def boundary (t : ℕ) (a : ℤ) (mute : ℕ) (p : ℕ) : Row :=
  if p = mute then Array.replicate p 0 else sweep a p (suffixList t)

theorem boundary_ok {mute : ℕ} (hp : p ∈ primes t)
    (ha : (upper (2*503) : ℤ) ≤ a)
    (hm : mute = 0 ∨ (upper (mute*t) : ℤ) ≤ a) :
    Pot p (zone t p ∅) (share t a w p) (fetch (boundary t a mute p)) := by
  obtain ⟨hp,hlt⟩ := mem_primes.mp hp
  rw [boundary]
  split
  · next he =>
    subst mute
    have hm' := hm.resolve_left hp.ne_zero
    have hc : score a (p*t) ≤ 0 := sub_nonpos.mpr hm'
    apply (pot_tail (Nat.mul_pos hp.pos (hp.pos.trans hlt)) hc).weaken _ _ _ hp
    · intro i hi
      exact hi.2.2.resolve_left (notMem_empty _)
    · intro i hi
      rw [share,ite_eq_right (not_lt.mpr (hi.2.2.resolve_left (notMem_empty _)))]
    · intro i hi
      unfold fetch
      rw [read_const _ _ hi,cell]
      split <;> omega
  · have he : ∀ i ∈ suffixList t, Nat.Prime i ∧ p < i := by
      intro i hi
      obtain ⟨h1,_,h2⟩ := mem_suffix.mp hi
      exact ⟨h1,hlt.trans_le h2⟩
    apply (sweep_ok hp ha he).weaken _ _ _ hp
    · intro i hi
      exact or_iff_not_imp_right.mpr fun hn => mem_suffix.mpr
        ⟨hi.1,lt_of_not_ge hn,hi.2.2.resolve_left (notMem_empty _)⟩
    · intro i hi
      rw [share,ite_eq_right (not_lt.mpr (hi.2.2.resolve_left (notMem_empty _)))]
    · exact fun _ _ => le_rfl

def start (t : ℕ) (a : ℤ) (mute : ℕ) : Sheet :=
  Array.ofFn fun i : Fin t =>
    if i.val.Prime then boundary t a mute i.val else #[]

theorem start_ok (w : ℕ → ℕ → ℤ) {mute : ℕ} (ha : (upper (2*503) : ℤ) ≤ a)
    (ht : (upper (t*t) : ℤ) ≤ a) (hm : mute = 0 ∨ (upper (mute*t) : ℤ) ≤ a) :
    Valid t ∅ a w (start t a mute) := by
  have hr : ∀ p ∈ primes t, lookup (start t a mute) p = boundary t a mute p := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_primes.mp hi
    rw [lookup,start,read_tab _ _ h2,ite_eq_left h1]
  refine ⟨by simp [start],(Int.natCast_nonneg _).trans ha,ht,by simp,?_,?_⟩
  · intro i hi
    rw [hr _ hi,boundary]
    split <;> simp [sweep_size]
  · intro i hi
    rw [hr _ hi]
    exact boundary_ok hi ha hm
end Audit.Exec
