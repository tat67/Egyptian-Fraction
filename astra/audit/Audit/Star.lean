import Audit.Demand
open Finset SemiprimeEgypt
namespace Audit.Star

def D (A : Finset ℕ) := ∏ p ∈ A, p
def mass (A B : Finset ℕ) := ∑ p ∈ B, D A / p
def raw (S A B : Finset ℕ) := ∑ p ∈ B, D A / p * (due S p).val
def frac (S A B : Finset ℕ) := raw S A B % D A
def center (S A B : Finset ℕ) := mass A B / frac S A B

def Good (S : Finset ℕ) (t : ℕ) (B : Finset ℕ) (q : ℕ) : Prop :=
  q.Prime ∧ t ≤ q ∧ total q B = 0 ∧ ∀ p ∈ B, due S p = (q : ZMod p)⁻¹

def Gate (S : Finset ℕ) (t : ℕ) (A B : Finset ℕ) (q : ℕ) : Prop :=
  0 < frac S A B ∧ frac S A B ≤ mass A B ∧ t ≤ q ∧ q = center S A B ∧
  mass A B % frac S A B = 0 ∧ (∀ p ∈ B, (q%p)*(due S p).val%p = 1) ∧ q.Prime

variable {S A B : Finset ℕ} {t q p : ℕ}

theorem positive (ha : A ⊆ primes t) : 0 < D A :=
  prod_pos fun _ h => (mem_primes.mp (ha h)).1.pos

theorem divides (h : p ∈ A) : p ∣ D A := dvd_prod_of_mem (fun i => i) h

theorem coprime (ha : A ⊆ primes t) (hq : q.Prime) (ht : t ≤ q) : ¬ q ∣ D A := by
  intro h
  obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
  obtain ⟨hpr,hlt⟩ := mem_primes.mp (ha hp)
  have he := (Nat.prime_dvd_prime_iff_eq hq hpr).mp hd
  omega

theorem mass_pos (ha : A ⊆ primes t) (hb : B ⊆ A) (hn : B.Nonempty) : 0 < mass A B :=
  sum_pos (fun _ hm => Nat.div_pos (Nat.le_of_dvd (positive ha) (divides (hb hm)))
    (mem_primes.mp (ha (hb hm))).1.pos) hn

theorem mass_lt (ha : A ⊆ primes t) (hc : B.card < q) : mass A B < q * D A := by
  have hh := sum_le_card_nsmul B (fun p => D A / p) (D A) (fun p _ => Nat.div_le_self _ _)
  rw [smul_eq_mul] at hh
  exact hh.trans_lt (Nat.mul_lt_mul_of_pos_right hc (positive ha))

theorem mass_iff (ha : A ⊆ primes t) (hb : B ⊆ A) (hq : q.Prime) (ht : t ≤ q) :
    q ∣ mass A B ↔ total q B = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hd : (D A : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact coprime ha hq ht
  have e : (mass A B : ZMod q) = D A * total q B := by
    rw [mass,total,Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro p hp
    have hh := mem_primes.mp (ha (hb hp))
    have hn := cast_ne hq hh.1 (ne_of_lt (hh.2.trans_le ht))
    have he : ((D A / p : ℕ) : ZMod q) * p = D A := by
      rw [← Nat.cast_mul,Nat.div_mul_cancel (divides (hb hp))]
    rw [← he, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rw [← ZMod.natCast_eq_zero_iff, e, mul_eq_zero]
  exact or_iff_right hd

theorem mod_eq (ha : A ⊆ primes t) (hb : B ⊆ A)
    (hg : Good S t B q) : q * raw S A B ≡ mass A B [MOD D A] := by
  rw [← ZMod.natCast_eq_natCast_iff, raw, mass, mul_sum, Nat.cast_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro p hp
  have hh := mem_primes.mp (ha (hb hp))
  have : Fact p.Prime := ⟨hh.1⟩
  have he : q * (due S p).val ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
      hg.2.2.2 p hp,mul_inv_cancel₀ (cast_ne hh.1 hg.1 (ne_of_gt (hh.2.trans_le hg.2.1))),
      Nat.cast_one]
  have hv := he.mul_left' (D A / p)
  rw [Nat.div_mul_cancel (divides (hb hp)),mul_one,mul_left_comm] at hv
  exact (ZMod.natCast_eq_natCast_iff ..).mpr hv

theorem recover (ha : A ⊆ primes t) (hb : B ⊆ A) (hg : Good S t B q)
    (hc : B.card < q) : mass A B = q * frac S A B := by
  have hd := (mass_iff ha hb hg.1 hg.2.1).mpr hg.2.2.1
  obtain ⟨x,hx⟩ := hd
  have hh := mod_eq ha hb hg
  rw [hx] at hh
  have hh' : raw S A B ≡ x [MOD D A] := Nat.ModEq.cancel_left_of_coprime
    ((hg.1.coprime_iff_not_dvd.mpr (coprime ha hg.1 hg.2.1)).symm) hh
  have hlt := mass_lt ha hc
  rw [hx] at hlt
  have hxl : x < D A := Nat.lt_of_mul_lt_mul_left hlt
  have he : frac S A B = x := (show raw S A B % D A = x % D A from hh').trans
    (Nat.mod_eq_of_lt hxl)
  rw [hx,he]

theorem inverse_iff (hp : p.Prime) (hq : q.Prime) (hl : p < q) :
    (q%p)*(due S p).val%p = 1 ↔ due S p = (q : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Nat.mod_eq_of_lt hp.one_lt]
  change (q%p)*(due S p).val ≡ 1 [MOD p] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_mod,
    ZMod.natCast_zmod_val, Nat.cast_one]
  constructor
  · intro h
    exact (inv_eq_of_mul_eq_one_right h).symm
  · intro h
    rw [h,mul_inv_cancel₀ (cast_ne hp hq hl.ne')]

theorem no_singleton (ha : B ⊆ primes t) (hg : Good S t B q)
    (hn : B.Nonempty) : 2 ≤ B.card := by
  by_contra! hc
  have h0 := card_pos.mpr hn
  obtain ⟨p,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
  have hh := mem_primes.mp (ha (mem_singleton_self p))
  have hh' := hg.2.2.1
  rw [total,sum_singleton] at hh'
  exact inv_ne hg.1 hh.1 (ne_of_lt (hh.2.trans_le hg.2.1)) hh'

theorem gate_iff (ha : A ⊆ primes t) (hb : B ⊆ A) (hn : B.Nonempty)
    (hc : B.card < t) : Gate S t A B q ↔ Good S t B q := by
  constructor
  · rintro ⟨_,_,ht,he,hd,hi,hq⟩
    have hx := Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr hd)
    have hy : q * frac S A B = mass A B := by rw [he,center]; exact hx
    refine ⟨hq,ht,(mass_iff ha hb hq ht).mp ⟨_,hy.symm⟩,?_⟩
    intro p hp
    have hh := mem_primes.mp (ha (hb hp))
    exact (inverse_iff hh.1 hq (hh.2.trans_le ht)).mp (hi p hp)
  · intro hg
    have he := recover ha hb hg (hc.trans_le hg.2.1)
    have hv := mass_pos ha hb hn
    have hf : 0 < frac S A B := by
      by_contra! hf
      rw [show frac S A B = 0 by omega,mul_zero] at he
      omega
    refine ⟨hf,Nat.le_of_dvd hv ⟨q,he.trans (mul_comm _ _)⟩,hg.2.1,?_,?_,?_,hg.1⟩
    · rw [center,he,Nat.mul_div_cancel _ hf]
    · rw [he,Nat.mul_mod_left]
    · intro p hp
      have hh := mem_primes.mp (ha (hb hp))
      exact (inverse_iff hh.1 hg.1 (hh.2.trans_le hg.2.1)).mpr (hg.2.2.2 p hp)

theorem determined (ha : A ⊆ primes t) (hb : B ⊆ A) (hn : B.Nonempty) (hc : B.card < t)
    (hg : Good S t B q) : q = center S A B := ((gate_iff ha hb hn hc).mpr hg).2.2.2.1

end Audit.Star
