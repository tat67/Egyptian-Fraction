import Audit.DP
import Audit.Witness

open Finset SemiprimeEgypt
namespace Audit.Dual

def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]
def P := small.toFinset
def price : ℤ := 68493150684932

theorem small_ok : (∀ i ∈ small, Nat.Prime i) ∧
    (∀ i < 73, Nat.Prime i → i ∈ small) ∧ (∀ i ∈ small, i < 73) ∧ small.Nodup := by
  decide +kernel

theorem mem_P {p : ℕ} : p ∈ P ↔ p.Prime ∧ p < 73 := by
  rw [P, List.mem_toFinset]
  exact ⟨fun h => ⟨small_ok.1 _ h,small_ok.2.2.1 _ h⟩,
    fun h => small_ok.2.1 _ h.2 h.1⟩

/-- Each packed digit yields one signed potential, compared without machine overflow. -/
def word (code r : ℕ) : ℤ :=
  (((code >>> (64*r)) % 18446744073709551616 : ℕ) : ℤ) - 9223372036854775808

inductive Trace where
  | base
  | step (q v code : ℕ) (t : Trace)

def table (p : ℕ) : Trace → ℕ → ℤ
  | .base => cell (score price (p*73))
  | .step _ _ code _ => word code

def support : Trace → List ℕ
  | .base => []
  | .step q _ _ t => q :: support t

def ok (p : ℕ) (w : ℕ → ℤ) : Trace → Bool
  | .base => true
  | .step q v c t => decide (v < p ∧ q*v%p = 1) &&
      (List.range p).all (fun r =>
        decide (max (table p t r) (table p t ((r+p-v)%p) + w q) ≤ word c r)) && ok p w t

def pay (split : ℕ → ℕ → ℤ) (p q : ℕ) : ℤ :=
  if q < 73 then split p q else score price (p*q)

def checkRow (sp : ℕ → ℕ → ℤ) (p : ℕ) (t : Trace) (M : ℤ) : Bool :=
  ok p (pay sp p) t && (small.all fun q => decide (p = q ∨ q ∈ support t)) &&
     decide (table p t 0 ≤ M)

theorem pot_ok {p : ℕ} (sp : ℕ → ℕ → ℤ) (hp : p.Prime)
    (t : Trace) (h : ok p (pay sp p) t = true) :
    Pot p (fun i => i ∈ support t ∨ 73 ≤ i) (pay sp p) (table p t) := by
  induction t with
  | base =>
    have hh : score price (p*73) ≤ 0 := by
      have hu := upper_anti (by decide : 0 < 2*73) (Nat.mul_le_mul_right 73 hp.two_le)
      have hv : (upper (2*73) : ℤ) = price := by decide +kernel
      unfold score
      omega
    apply (pot_tail (Nat.mul_pos hp.pos (by decide)) hh).weaken _ _ _ hp
    · simp [support]
    · intro i hi
      simp only [support, List.not_mem_nil, false_or] at hi
      simp [pay,not_lt.mpr hi]
    · exact fun _ _ => le_rfl
  | step q v c t ih =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    have hi := (ih h.2).transition hp h.1.1.1 h.1.1.2 h.1.2
    simp only [support, List.mem_cons, or_assoc, table]
    exact hi

theorem local_pay {sp : ℕ → ℕ → ℤ} {p : ℕ} {t : Trace} {M : ℤ}
    (hp : p.Prime) (hr : checkRow sp p t M = true)
    {T : Finset ℕ} (hs : Target T) : ∑ q ∈ nbr T p, pay sp p q ≤ M := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
  have hh := pot_ok sp hp t hr.1.1
  have hc : ∀ i ∈ nbr T p, i ∈ support t ∨ 73 ≤ i := by
    intro i hi
    have hf : Legal T := hs.1
    have ⟨hi',hne⟩ := hf.nbr hp hi
    exact or_iff_not_imp_right.mpr (fun hl =>
      (hr.1.2 i (small_ok.2.1 i (lt_of_not_ge hl) hi')).resolve_left hne.symm)
  have he := hh (nbr T p) hc
  rw [total_nbr, hs.localCond p hp, ZMod.val_zero] at he
  exact he.trans hr.2

structure Book where
  sp : ℕ → ℕ → ℤ
  t : ℕ → Trace
  bound : ℕ → ℤ
  bonus : ℤ

def extra (B : Book) (d : ℕ) : ℤ := if d = 221 then B.bonus else 0

def accept (B : Book) : Bool :=
  small.all fun p => checkRow B.sp p (B.t p) (B.bound p) &&
    small.all (fun q => decide (p < q →
      score price (p*q) + extra B (p*q) = B.sp p q + B.sp q p))

def cost (B : Book) := (small.map B.bound).sum

theorem accept_iff {B : Book} : accept B = true ↔
    ∀ p ∈ small, checkRow B.sp p (B.t p) (B.bound p) = true ∧
    ∀ q ∈ small, p < q → score price (p*q) + extra B (p*q) = B.sp p q + B.sp q p := by
  simp only [accept, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem global_charge {B : Book} (h : accept B = true) {d : ℕ} (hd : IsSP d) :
    score price d + extra B d ≤
      ∑ p ∈ P, if p ∣ d then pay B.sp p (d/p) else 0 := by
  obtain ⟨p,q,hp,hq,hlt,rfl⟩ := hd
  rw [charge_pair (w := pay B.sp) (fun r hr => (mem_P.mp hr).1) hp hq hlt.ne]
  simp only [mem_P]
  by_cases b : q < 73
  · have a := hlt.trans b
    have hr := (accept_iff.mp h p (small_ok.2.1 p a hp)).2 q (small_ok.2.1 q b hq) hlt
    simp [pay, hp, hq, a, b, hr]
  · have hne : p*q ≠ 221 := by
      intro he
      have hdv : q ∣ 13 * 17 := by rw [show 13*17 = p*q by omega]; exact dvd_mul_left _ _
      rcases prime_dvd_sp (by decide : Nat.Prime 13) (by decide : Nat.Prime 17) hq hdv
        with hh | hh <;> omega
    by_cases a : p < 73
    · simp [pay, b, a, hp, extra, hne]
    · have hh := upper_anti (by decide : 0 < 2*73)
        (Nat.mul_le_mul hp.two_le (le_of_not_gt b))
      have hv : (upper (2*73) : ℤ) = price := by decide +kernel
      simp [a,b,extra,hne,score]
      omega

theorem majorant {B : Book} (h : accept B = true) {T : Finset ℕ} (hs : Target T) :
    (U : ℤ) + (if 221 ∈ T then B.bonus else 0) ≤ T.card * price + cost B := by
  have hx := sum_le_sum (s := T) fun d hd => global_charge h (hs.1 d hd)
  rw [← charge_sum T P (pay B.sp)] at hx
  have hy : ∑ p ∈ P, ∑ q ∈ nbr T p, pay B.sp p q ≤ cost B := by
    have he : ∑ p ∈ P, B.bound p = cost B := by
      have helper : ∀ l : List ℕ, l.Nodup →
          ∑ p ∈ l.toFinset, B.bound p = (l.map B.bound).sum := by
        intro l hn
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hn
          rw [List.toFinset_cons, sum_insert (by simpa using hn.1), ih hn.2]
          simp
      exact helper small small_ok.2.2.2
    rw [← he]
    exact sum_le_sum fun p hp =>
      local_pay (mem_P.mp hp).1 (accept_iff.mp h p (List.mem_toFinset.mp hp)).1 hs
  have he := hx.trans hy
  simp only [score, extra, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    sum_ite_eq'] at he
  have hl := hs.gain_lower
  unfold gain at hl
  omega

theorem case_bound {B : Book} {u : Bool} (h : accept B = true)
    (gap : 45*price + cost B < (U : ℤ) + (if u then B.bonus else 0))
    {T : Finset ℕ} (hs : Target T) (hu : decide (221 ∈ T) = u) : 46 ≤ T.card := by
  have hh := majorant h hs
  subst u
  simp only [decide_eq_true_eq] at gap
  by_contra hlt
  have hc : (T.card : ℤ) ≤ 45 := by omega
  have hprice : 0 ≤ price := by decide +kernel
  exact (not_lt_of_ge (hh.trans (add_le_add_left (mul_le_mul_of_nonneg_right hc hprice) _))) gap

end Audit.Dual
