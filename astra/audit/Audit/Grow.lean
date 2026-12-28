import Audit.Tables

open Finset SemiprimeEgypt
namespace Audit.Exec

def GoodEdge (t p q : ℕ) := p.Prime ∧ q.Prime ∧ p < q ∧ q < t

variable {t p q : ℕ} {F : SetN} {a : ℤ} {w : ℕ → ℕ → ℤ} {m : Sheet}

theorem GoodEdge.internal (h : GoodEdge t p q) : Internal t (p*q) :=
  ⟨p,q,h.1,h.2.1,h.2.2.1,h.2.2.2,rfl⟩

theorem GoodEdge.mem₁ (h : GoodEdge t p q) : p ∈ primes t :=
  mem_primes.mpr ⟨h.1,h.2.2.1.trans h.2.2.2⟩

theorem GoodEdge.mem₂ (h : GoodEdge t p q) : q ∈ primes t :=
  mem_primes.mpr ⟨h.2.1,h.2.2.2⟩

def liftRow (w : ℕ → ℕ → ℤ) (m : Sheet) (p q : ℕ) :=
  bump p (inv p q) (w p q) (lookup m p)

def grow (w : ℕ → ℕ → ℤ) (m : Sheet) (p q : ℕ) : Sheet :=
  (m.setIfInBounds p (liftRow w m p q)).setIfInBounds q (liftRow w m q p)

theorem grow_size (w : ℕ → ℕ → ℤ) (m : Sheet) (p q : ℕ) :
    (grow w m p q).size = m.size := by simp [grow]

theorem read_grow (w : ℕ → ℕ → ℤ) {r : ℕ} (hr : r < m.size) (p q : ℕ) :
    lookup (grow w m p q) r =
    if q = r then liftRow w m q p else if p = r then liftRow w m p q else lookup m r := by
  unfold lookup grow
  rw [read_set _ _ (by simpa using hr),read_set _ _ hr]

theorem Valid.axis (h : Valid t F a w m) (hp : p ∈ primes t) (hq : q ∈ primes t)
    (hne : p ≠ q) :
    Pot p (zone t p (insert (p*q) F)) (share t a w p) (fetch (liftRow w m p q)) := by
  have hh := (mem_primes.mp hp).1
  have ht := (mem_primes.mp hq).2
  have he := (h.pressure p hp).transition (g := fetch (liftRow w m p q)) hh
    (inv_lt hh q) (inv_eq hh (mem_primes.mp hq).1 hne) (by
      intro r hr
      rw [liftRow,bump_eq _ _ _ hr,share,ite_eq_left ht])
  apply he.weaken _ (fun _ _ => le_rfl) (fun _ _ => le_rfl) hh
  intro i hi
  obtain ⟨hip,hne',hmem⟩ := hi
  rcases hmem with hm | hm
  · rcases mem_insert.mp hm with h1|h1
    · exact Or.inl (Nat.eq_of_mul_eq_mul_left hh.pos h1)
    · exact Or.inr ⟨hip,hne',Or.inl h1⟩
  · exact Or.inr ⟨hip,hne',Or.inr hm⟩

theorem Valid.grow (h : Valid t F a w m) (hg : GoodEdge t p q)
    (hw : w p q + w q p = score a (p*q)) :
    Valid t (insert (p*q) F) a w (Exec.grow w m p q) := by
  have hh := hg.2.2.1
  refine ⟨by rw [grow_size];exact h.size,h.positive,h.cutoff,?_,?_,?_⟩
  · intro i hi j hj hij he
    rcases mem_insert.mp he with he | he
    · obtain ⟨rfl,rfl⟩ := ordered_unique (mem_primes.mp hi).1 (mem_primes.mp hj).1
        hg.1 hg.2.1 hij hh he
      exact hw
    exact h.split i hi j hj hij he
  · intro i hi
    rw [read_grow _ ((mem_primes.mp hi).2.trans_le h.size)]
    split
    · next he => simp [liftRow,bump,he]
    split
    · next he => simp [liftRow,bump,he]
    exact h.span i hi
  · intro i hi
    rw [read_grow _ ((mem_primes.mp hi).2.trans_le h.size)]
    by_cases hj : q = i
    · subst i
      rw [ite_eq_left rfl, mul_comm p q]
      exact h.axis hg.mem₂ hg.mem₁ hh.ne'
    rw [ite_eq_right hj]
    by_cases hi' : p = i
    · subst i
      rw [ite_eq_left rfl]
      exact h.axis hg.mem₁ hg.mem₂ hh.ne
    rw [ite_eq_right hi']
    have hip := (mem_primes.mp hi).1
    apply (h.pressure i hi).weaken _ (fun _ _ => le_rfl) (fun _ _ => le_rfl) hip
    intro j hv
    obtain ⟨h1,h2,h3⟩ := hv
    refine ⟨h1,h2,?_⟩
    rcases h3 with hm|hm
    · rcases mem_insert.mp hm with he|he
      · have hd : i ∣ p*q := by rw [← he]; exact dvd_mul_right _ _
        exact ((prime_dvd_sp hg.1 hg.2.1 hip hd).elim (Ne.symm hi') (Ne.symm hj)).elim
      exact Or.inl he
    exact Or.inr hm

def level (m : Sheet) (S : SetN) (p : ℕ) := fetch (lookup m p) (due S p).val
def amount (a : ℤ) (t : ℕ) (m : Sheet) (S : SetN) : ℤ :=
  a * (48 - (S.card : ℤ)) - need S + ∑ i ∈ primes t, level m S i

theorem telescope {f g : ℕ → ℤ} (he : GoodEdge t p q)
    (hh : ∀ i ∈ primes t, i ≠ p → i ≠ q → f i = g i) :
    ∑ i ∈ primes t, f i = ∑ i ∈ primes t, g i - g p - g q + f p + f q := by
  have heq := mem_erase.mpr ⟨he.2.2.1.ne',he.mem₂⟩
  have hi : ∑ i ∈ ((primes t).erase p).erase q, f i =
      ∑ i ∈ ((primes t).erase p).erase q, g i := by
    exact sum_congr rfl fun i hi =>
      hh _ (mem_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase (mem_of_mem_erase hi))
        (ne_of_mem_erase hi)
  rw [← sum_erase_add _ f he.mem₁,← sum_erase_add _ f heq,
      ← sum_erase_add _ g he.mem₁,← sum_erase_add _ g heq, hi]
  omega

end Audit.Exec
