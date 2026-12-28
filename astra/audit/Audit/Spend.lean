import Audit.Cap
import Audit.Star

open Finset SemiprimeEgypt
namespace Audit

variable {S W : Finset ℕ} {t q p : ℕ}

/-- Small demands are unchanged by skipping vertices that have no selected incident edge. -/
theorem Inside.skip (hs : Inside S t) (ht : t ≤ q) : act S q = act S t := by
  ext i
  simp only [mem_act]
  constructor
  · rintro ⟨⟨hp,_⟩,hn⟩
    exact ⟨⟨hp,lt_of_not_ge (fun hl => hn (hs.due hp hl))⟩,hn⟩
  · exact fun h => ⟨⟨h.1.1,h.1.2.trans_le ht⟩,h.2⟩

theorem Inside.mono (h : Inside S t) (ht : t ≤ q) : Inside S q :=
  fun d hd p hp hm => (h d hd p hp hm).trans_le ht

theorem Beyond.erase (h : Beyond W t) (d : ℕ) : Beyond (W.erase d) t :=
  fun i hi j hj hm => h i hi j hj (mem_of_mem_erase hm)

theorem head_count (S : Finset ℕ) (hq : q.Prime) :
    (act S (q+1)).card = (act S q).card + (if due S q = 0 then 0 else 1) := by
  have he : act S (q+1) = if due S q = 0 then act S q else insert q (act S q) := by
    ext i
    by_cases e : i = q
    · subst i; by_cases hh : due S q = 0 <;> simp [hh,hq]
    · by_cases hh : due S q = 0 <;> simp [hh,e,show i < q+1 ↔ i < q by omega]
  rw [he]
  split
  · simp
  · rw [card_insert_of_notMem (by simp)]

def spend (p q r : ℕ) : ℕ :=
  if q*r%p = 1 then 0 else if r = 0 then 2 else 1

theorem just_done (S : Finset ℕ) (hp : p.Prime) (hq : q.Prime) (hl : p < q) :
    q * (due S p).val % p = 1 ↔ due S p = (q : ZMod p)⁻¹ := by
  rw [← Nat.mod_mul_mod]
  exact Star.inverse_iff hp hq hl

theorem update_act (hp : p.Prime) (hq : q.Prime) (hl : p < q) (hd : p*q ∉ S) :
    act (insert (p*q) S) q =
    if due S p = (q : ZMod p)⁻¹ then (act S q).erase p
    else insert p ((act S q).erase p) := by
  ext i
  by_cases hi : i = p
  · subst i
    by_cases hh : due S p = (q : ZMod p)⁻¹
    · simp [hh,due_take_left hp.pos hd]
    · simp [hp,hl,hh,due_take_left hp.pos hd,sub_ne_zero.mpr hh]
  by_cases hg : i.Prime ∧ i < q
  · have he := due_take_other hp hq hg.1 hi hg.2.ne hd
    split <;> simp [hi,he]
  · split <;> simp [hi,hg]

theorem spend_exact (hp : p.Prime) (hq : q.Prime) (hl : p < q) (hd : p*q ∉ S) :
    (insert (p*q) S).card + (act (insert (p*q) S) q).card =
    S.card + (act S q).card + spend p q (due S p).val := by
  rw [card_insert_of_notMem hd,update_act hp hq hl hd]
  have hz := ZMod.val_eq_zero (due S p)
  have hv := just_done S hp hq hl
  unfold spend
  by_cases hr : due S p = 0
  · have hx : due S p ≠ (q : ZMod p)⁻¹ := by rw [hr]; exact (inv_ne hp hq hl.ne').symm
    have hm : p ∉ act S q := by simp [hr]
    rw [ite_eq_right hx,erase_eq_of_notMem hm,card_insert_of_notMem hm,ite_eq_right (mt hv.mp hx),
       ite_eq_left (hz.mpr hr)]
    omega
  have hm : p ∈ act S q := mem_act.mpr ⟨⟨hp,hl⟩,hr⟩
  have hc := card_erase_add_one hm
  by_cases hh : due S p = (q : ZMod p)⁻¹
  · rw [ite_eq_left hh,ite_eq_left (hv.mpr hh)]
    omega
  · rw [ite_eq_right hh,card_insert_of_notMem (notMem_erase _ _),
      ite_eq_right (mt hv.mp hh),ite_eq_right (mt hz.mp hr)]
    omega

theorem Ext.can_spend (h : Ext S W) (hp : p.Prime) (hq : q.Prime)
    (hl : p < q) (hw : Beyond W q) (he : p*q ∈ W) :
    spend p q (due S p).val ≤ spare S q := by
  have hd : p*q ∉ S := fun hm => disjoint_left.mp h.apart hm he
  have hv := (h.force he).act_bound (hw.erase _)
  rw [spend_exact hp hq hl hd] at hv
  unfold spare
  omega

theorem Ext.skipped (h : Ext S W) (hs : Inside S t) (ht : t ≤ q)
    (hp : p.Prime) (hq : q.Prime) (hl : p < q) (hw : Beyond W q)
    (he : p*q ∈ W) (hlo : spare S t < 2) : p ∈ act S t := by
  have hv := h.can_spend hp hq hl hw he
  rw [spare,hs.skip ht] at hv
  rw [← hs.skip ht]
  apply mem_act.mpr
  refine ⟨⟨hp,hl⟩,?_⟩
  intro hz
  have he1 : spend p q (due S p).val = 2 := by
    rw [hz, ZMod.val_zero]
    simp [spend]
  rw [he1] at hv
  exact (Nat.not_le_of_gt hlo) hv

theorem take_need {d : ℕ} (hd : d ∉ S) :
    need (insert d S) = need S - (upper d : ℤ) := by
  rw [need, need, sum_insert hd]
  omega

end Audit
