import Audit.BalanceRun
open Finset SemiprimeEgypt
namespace Audit.Exec

/-- The named widths here are mathematical intervals for the corresponding C++ types. -/
def Signed (w : ℕ) (z : ℤ) := -(2:ℤ)^(w-1) ≤ z ∧ z < (2:ℤ)^(w-1)
def fits (w v : ℕ) := v < 2^(w-1)
def unitZ : ℤ := U
def penny : ℤ := 100000000000000
def Bounded (p : ℕ) (b : ℤ) (y : Row) :=
  y.size = p ∧ ∀ r, r < p → |fetch y r| ≤ b

variable {p q t n v i : ℕ} {a b c : ℤ} {y : Row} {xs : List ℕ}

theorem word64 {z : ℤ} (h : |z| ≤ 900 * unitZ) : Signed 64 z := by
  rw [abs_le] at h
  norm_num [Signed,unitZ,U] at *
  omega

theorem constants : 100*penny = unitZ ∧ 0 < penny ∧ 0 < unitZ ∧
    (∀ a ∈ rates, 0 < a ∧ a ≤ penny) ∧ (∀ a ∈ coreRates, 0 < a ∧ a ≤ penny) ∧
    (upper (2*79) : ℤ) ≤ penny := by decide +kernel

theorem penny_score (ha : 0 < a ∧ a ≤ penny) (hp : 2 ≤ p) (hq : 79 ≤ q) :
    |score a (p*q)| ≤ penny := by
  have hh : (upper (p*q) : ℤ) ≤ penny := (Int.ofNat_le.mpr
    (upper_anti (by decide : 0 < 2*79) (Nat.mul_le_mul hp hq))).trans constants.2.2.2.2.2
  rw [abs_le,score]
  omega

theorem Bounded.mono (h : Bounded p b y) (hle : b ≤ c) : Bounded p c y :=
  ⟨h.1,fun i hi => (h.2 i hi).trans hle⟩

theorem Bounded.bump (h : Bounded p b y) {w : ℤ} (_hc : 0 ≤ c) (hw : |w| ≤ c) (v : ℕ) :
    Bounded p (b+c) (Exec.bump p v w y) := by
  refine ⟨by simp [Exec.bump],?_⟩
  intro i hi
  rw [bump_eq _ _ _ hi,abs_le]
  have hi' := abs_le.mp (h.2 _ hi)
  have hj' := abs_le.mp (h.2 _ (Nat.mod_lt (i+p-v) (Nat.zero_le i |>.trans_lt hi)))
  have hw' := abs_le.mp hw
  omega

theorem bounded_base (ha : 0 < a ∧ a ≤ penny) (hp : 2 ≤ p) :
    Bounded p penny (base a p) := by
  refine ⟨by simp [base],?_⟩
  intro i hi
  rw [base,fetch,read_tab _ _ hi,cell]
  split
  · simpa using constants.2.1.le
  · exact penny_score ha hp (by decide)

theorem bounded_sweep (ha : 0 < a ∧ a ≤ penny) (hp : 2 ≤ p) (hc : penny ≤ c)
    (hh : ∀ j ∈ xs, |score a (p*j)| ≤ c) :
    Bounded p (((xs.length:ℤ)+1)*c) (sweep a p xs) := by
  induction xs with
  | nil => simpa [sweep] using (bounded_base ha hp).mono hc
  | cons i xs ih =>
    have hm := ih (fun j hj => hh j (List.mem_cons_of_mem _ hj))
    rw [sweep]
    apply (hm.bump (constants.2.1.le.trans hc) (hh _ List.mem_cons_self) _).mono
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    omega


def smallP (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 23).all fun i => decide (i < 2 ∨ p ≤ i ∨ p%i ≠ 0)

theorem smallP_ok (hp : p < 529) : smallP p = true ↔ p.Prime := by
  simp only [smallP,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨hl,ht⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hl,?_⟩
    intro i hi hx hd
    have hs : p.sqrt < 23 := Nat.sqrt_lt.mpr hp
    have hh := ht i (hx.trans_lt hs)
    have hm := Nat.sqrt_lt_self hl
    have he := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  · intro h
    refine ⟨h.two_le,fun i _ => ?_⟩
    by_cases hd : p%i = 0
    · have := h.eq_one_or_self_of_dvd _ (Nat.dvd_iff_mod_eq_zero.mpr hd)
      omega
    exact Or.inr (Or.inr hd)

theorem small_length (ht : t ≤ 529) :
    (desc t).length = ((List.range t).filter smallP).length := by
  rw [desc,List.length_reverse]
  congr 1
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,smallP_ok ((List.mem_range.mp hi).trans_le ht)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem prime_dimensions : (desc 79).length = 21 ∧ (desc 83).length = 22 ∧
    (desc 503).length = 95 ∧ Nat.Prime 79 ∧ Nat.Prime 83 ∧ Nat.Prime 503 := by
  rw [small_length (by decide : 79 ≤ 529),small_length (by decide : 83 ≤ 529),
    small_length (by decide : 503 ≤ 529),← smallP_ok (by decide : 79 < 529),
    ← smallP_ok (by decide : 83 < 529),← smallP_ok (by decide : 503 < 529)]
  decide +kernel

theorem suffix_length (t : ℕ) : (suffixList t).length ≤ 95 := by
  have h := List.length_filter_le (fun q => decide (t ≤ q)) (desc 503).reverse
  simpa [suffixList,prime_dimensions.2.2.1] using h

theorem bounded_suffix (ha : a ∈ rates) (hp : 2 ≤ p) (ht : 79 ≤ t) :
    Bounded p unitZ (sweep a p (suffixList t)) := by
  have hx := constants.2.2.2.1 a ha
  apply (bounded_sweep hx hp (le_refl penny)
    (fun j hj => penny_score hx hp (ht.trans (mem_suffix.mp hj).2.2))).mono
  have := suffix_length t
  unfold penny unitZ U
  omega

theorem bounded_prepare (ha : a ∈ rates) (hp : 2 ≤ p) (t : ℕ) :
    Bounded p (96*unitZ) (sweep a p (suffixList t)) := by
  have hx := constants.2.2.2.1 a ha
  have hc : penny ≤ unitZ := by decide
  apply (bounded_sweep hx hp hc
    (fun j _ => bounded_score hx.1 (hx.2.trans hc) (p*j))).mono
  have := suffix_length t
  unfold unitZ U
  omega

theorem Desc_le {t n : ℕ} (h : t ≤ n) : (desc t).length ≤ (desc n).length := by
  have he : (desc t).reverse.toFinset ⊆ (desc n).reverse.toFinset := by
    intro i hi
    rw [List.mem_toFinset,List.mem_reverse,mem_desc] at hi ⊢
    exact ⟨hi.1,hi.2.trans_le h⟩
  have hh := card_le_card he
  rwa [List.toFinset_card_of_nodup (List.nodup_reverse.mpr (nodup_desc _)),
    List.toFinset_card_of_nodup (List.nodup_reverse.mpr (nodup_desc _)),
    List.length_reverse,List.length_reverse] at hh

theorem start_range (ha : a ∈ coreRates) (hp : p ∈ primes t) (ht : 79 ≤ t) :
    Bounded p unitZ (lookup (start t a 0) p) := by
  obtain ⟨hp,hl⟩ := mem_primes.mp hp
  rw [lookup,start,read_tab _ _ hl,ite_eq_left hp,boundary,ite_eq_right hp.ne_zero]
  exact bounded_suffix (List.mem_append_left _ ha) hp.two_le ht

end Audit.Exec
