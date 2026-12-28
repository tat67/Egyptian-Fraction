import Audit.Rows
open Finset
namespace Audit

/-- A potential is allowed to overestimate unattainable residues. -/
def Pot (p : ℕ) (A : ℕ → Prop) (w : ℕ → ℤ) (f : ℕ → ℤ) : Prop :=
  ∀ N : Finset ℕ, (∀ q ∈ N, A q) → ∑ q ∈ N, w q ≤ f (total p N).val

def cell (c : ℤ) (r : ℕ) : ℤ := if r = 0 then 0 else c

variable {p q t v : ℕ} {A B : ℕ → Prop} {w z f g : ℕ → ℤ}

theorem Pot.weaken (hf : Pot p A w f) (h : ∀ i, B i → A i)
    (hw : ∀ i, B i → z i ≤ w i) (hg : ∀ r < p, f r ≤ g r)
    (hp : p.Prime) : Pot p B z g := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro N hn
  exact (sum_le_sum fun i hi => hw i (hn i hi)).trans
    ((hf N fun i hi => h i (hn i hi)).trans (hg _ (ZMod.val_lt _)))

theorem pot_base {c : ℤ} (hc : c ≤ 0) (hw : ∀ i, A i → w i ≤ c) :
    Pot p A w (cell c) := by
  intro N hn
  by_cases ht : (total p N).val = 0
  · rw [cell, ite_eq_left ht]
    exact sum_nonpos fun i hi => (hw i (hn i hi)).trans hc
  rw [cell, ite_eq_right ht]
  have he : N.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h, total] at ht
  obtain ⟨i,hi⟩ := he
  rw [← sum_erase_add _ _ hi]
  have hh : ∑ x ∈ N.erase i, w x ≤ 0 :=
    sum_nonpos fun x hx => (hw x (hn x (mem_of_mem_erase hx))).trans hc
  exact (add_le_of_nonpos_left hh).trans (hw i (hn i hi))

theorem pot_tail {a : ℤ} (hpos : 0 < p * t) (h0 : score a (p*t) ≤ 0) :
    Pot p (t ≤ ·) (fun x => score a (p*x)) (cell (score a (p*t))) := by
  refine pot_base h0 ?_
  intro i hi
  have hu := upper_anti hpos (Nat.mul_le_mul_left p hi)
  unfold score
  omega

/-- One modular 0/1 recurrence, allowing a checked majorant rather than requiring equality. -/
theorem Pot.step (hf : Pot p A w f) (hp : p.Prime)
    (leave : ∀ r < p, f r ≤ g r)
    (take : ∀ r : ZMod p, f (r - (q : ZMod p)⁻¹).val + w q ≤ g r.val) :
    Pot p (fun i => i = q ∨ A i) w g := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro N hN
  by_cases h : q ∈ N
  · have htail := hf (N.erase q) fun i hi =>
      (hN i (mem_of_mem_erase hi)).resolve_left (ne_of_mem_erase hi)
    have he : total p (N.erase q) = total p N - (q : ZMod p)⁻¹ := by
      rw [eq_sub_iff_add_eq, total, total, sum_erase_add _ _ h]
    rw [he] at htail
    rw [← sum_erase_add _ _ h]
    exact (add_le_add_left htail (w q)).trans (take _)
  · exact (hf N fun i hi => (hN i hi).resolve_left fun hii => h (hii ▸ hi)).trans
      (leave _ (ZMod.val_lt _))

theorem Pot.transition (hf : Pot p A w f) (hp : p.Prime) (hv : v < p)
    (he : q*v%p = 1) (h : ∀ r < p, max (f r) (f ((r+p-v)%p) + w q) ≤ g r) :
    Pot p (fun i => i = q ∨ A i) w g := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine hf.step hp (fun r hr => (max_le_iff.mp (h r hr)).1) ?_
  intro r
  rw [idx_sub hp r hv he]
  exact (max_le_iff.mp (h _ (ZMod.val_lt r))).2

def extendCell (p v : ℕ) (c : ℤ) (f : ℕ → ℤ) (r : ℕ) :=
  max (f r) (f ((r+p-v)%p) + c)

theorem Pot.extend (hf : Pot p A w f) (hp : p.Prime) (hv : v < p) (he : q*v%p = 1) :
    Pot p (fun i => i = q ∨ A i) w (extendCell p v (w q) f) :=
  hf.transition hp hv he fun _ _ => le_rfl

theorem Pot.row {S W : Finset ℕ} (hf : Pot p A w f) (hp : p.Prime) (h : Ext S W)
    (ha : ∀ q ∈ nbr W p, A q) : ∑ q ∈ nbr W p, w q ≤ f (due S p).val := by
  rw [← h.demand hp]
  exact hf _ ha

end Audit
