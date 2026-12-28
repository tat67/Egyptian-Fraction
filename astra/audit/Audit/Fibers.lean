import Audit.Star
open Finset SemiprimeEgypt
namespace Audit

theorem ordered_unique {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hlt : p < q) (hlt' : r < s) (he : p*q = r*s) :
    p = r ∧ q = s := by
  have hd : p ∣ r*s := he ▸ dvd_mul_right _ _
  have he' : r ∣ p*q := he.symm ▸ dvd_mul_right _ _
  rcases prime_dvd_sp hr hs hp hd with h|h
  · subst r
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hp.pos he⟩
  · rcases prime_dvd_sp hp hq hr he' with hr|hr <;> omega

namespace Star
def group (A : Finset ℕ) (f : ℕ → ℕ) (q : ℕ) := A.filter (fun p => f p = q)
def edges (A : Finset ℕ) (f : ℕ → ℕ) := A.image (packed f)
def block (B : Finset ℕ) (q : ℕ) := B.image (· * q)

structure Label (A : Finset ℕ) (t : ℕ) (f : ℕ → ℕ) : Prop where
  small : A ⊆ primes t
  big : ∀ p ∈ A, (f p).Prime ∧ t ≤ f p

structure Valid (S : Finset ℕ) (t : ℕ) (A seen : Finset ℕ) (f : ℕ → ℕ) : Prop extends
    Label A t f where
  fresh : ∀ p ∈ A, f p ∉ seen
  good : ∀ p ∈ A, Good S t (group A f (f p)) (f p)

variable {S W A B seen : Finset ℕ} {t p q : ℕ} {f g : ℕ → ℕ}

theorem Label.edge (h : Label A t f) (hp : p ∈ A) :
    p.Prime ∧ (f p).Prime ∧ p < f p := by
  obtain ⟨h1,h2⟩ := mem_primes.mp (h.small hp)
  exact ⟨h1,(h.big p hp).1,h2.trans_le (h.big p hp).2⟩

theorem Label.inj (h : Label A t f) : Set.InjOn (packed f) ↑A := by
  intro i hi j hj he
  have a := h.edge hi
  have b := h.edge hj
  exact (ordered_unique a.1 a.2.1 b.1 b.2.1 a.2.2 b.2.2 he).1

theorem Label.card (h : Label A t f) : (edges A f).card = A.card := card_image_iff.mpr h.inj

theorem Label.legal (h : Label A t f) : Legal (edges A f) := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  have hh := h.edge hi
  exact ⟨i,f i,hh.1,hh.2.1,hh.2.2,rfl⟩

theorem Label.on_low (h : Label A t f) (hp : p.Prime) (hl : p < t) :
    nbr (edges A f) p = if p ∈ A then {f p} else ∅ := by
  ext j
  rw [mem_nbr hp.pos]
  constructor
  · intro hm
    obtain ⟨i,hi,he⟩ := mem_image.mp hm
    have hh := h.edge hi
    have hd : p ∣ i*f i := by rw [show i * f i = p*j from he]; exact dvd_mul_right _ _
    have ho := (h.big i hi).2
    have heq := (prime_dvd_sp hh.1 hh.2.1 hp hd).resolve_right (by omega)
    subst p
    rw [ite_eq_left hi,mem_singleton]
    exact (Nat.eq_of_mul_eq_mul_left hh.1.pos he).symm
  · split
    · next hv =>
        rw [mem_singleton]
        rintro rfl
        exact mem_image_of_mem (packed f) hv
    · simp

theorem Label.on_high (h : Label A t f) (hq : q.Prime) (hl : t ≤ q) :
    nbr (edges A f) q = group A f q := by
  ext j
  rw [mem_nbr hq.pos,group,mem_filter]
  constructor
  · intro hm
    obtain ⟨i,hi,he⟩ := mem_image.mp hm
    have hh := h.edge hi
    have hd : q ∣ i*f i := by rw [show i * f i = q*j from he]; exact dvd_mul_right _ _
    have ho := (mem_primes.mp (h.small hi)).2
    have heq := (prime_dvd_sp hh.1 hh.2.1 hq hd).resolve_left (by omega)
    have he' : i * q = j * q := by rw [mul_comm j,← he,packed,← heq]
    have hv := Nat.eq_of_mul_eq_mul_right hq.pos he'
    subst j
    exact ⟨hi,heq.symm⟩
  · rintro ⟨hj,he⟩
    exact mem_image.mpr ⟨j,hj,by rw [packed,he,mul_comm]⟩

theorem Label.any_eq (h : Label A t f) (hg : Label A t g) (he : edges A f = edges A g) :
    ∀ i ∈ A, f i = g i := by
  intro i hi
  obtain ⟨hp,hl⟩ := mem_primes.mp (h.small hi)
  have hh := h.on_low hp hl
  rw [he,hg.on_low hp hl,ite_eq_left hi,ite_eq_left hi] at hh
  exact singleton_inj.mp hh.symm

theorem Valid.demand (h : Valid S t A seen f) (hp : p ∈ A) :
    due S p = (f p : ZMod p)⁻¹ :=
  (h.good p hp).2.2.2 p (mem_filter.mpr ⟨hp,rfl⟩)

theorem inside_disjoint (hs : Inside S t) (h : Label A t f) : Disjoint S (edges A f) := by
  rw [disjoint_right]
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  exact hs.ne (h.big i hi).1 (h.big i hi).2

theorem Label.beyond (h : Label A t f) : Beyond (edges A f) t := by
  intro i hi j hj hm
  obtain ⟨p,hp,he⟩ := mem_image.mp hm
  have hh := h.big p hp
  have hd : f p ∣ i*j := by rw [← he,packed]; exact dvd_mul_left _ _
  obtain ⟨hip,hit⟩ := mem_primes.mp hi
  obtain ⟨hjp,hjt⟩ := mem_primes.mp hj
  rcases prime_dvd_sp hip hjp hh.1 hd with h1|h1 <;> omega

theorem of_complete (h : Ext S W) (hs : Inside S t) (hw : Beyond W t)
    (hc : S.card + (act S t).card = 48) :
    ∃ f : ℕ → ℕ, Valid S t (act S t) ∅ f ∧ edges (act S t) f = W := by
  have hsmall : act S t ⊆ primes t := filter_subset _ _
  have hp := fun i (hm : i ∈ primes t) => (mem_primes.mp hm).1
  obtain ⟨f,hf⟩ := choose_legs h hp hw
  have hbig : ∀ p ∈ act S t, (f p).Prime ∧ t ≤ f p := fun p hm =>
    ⟨hf.prime p hm,le_of_not_gt fun hl => hf.out p hm (mem_primes.mpr ⟨hf.prime p hm,hl⟩)⟩
  have he : edges (act S t) f = W := hf.eq h hc
  have hl : Label (act S t) t f := ⟨hsmall,hbig⟩
  refine ⟨f,⟨hl,fun _ _ => notMem_empty _,?_⟩,he⟩
  intro p hm
  have hh := hbig p hm
  refine ⟨hh.1,hh.2,?_,?_⟩
  · rw [← hl.on_high hh.1 hh.2,he,h.demand hh.1,hs.due hh.1 hh.2]
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    rw [← hi']
    exact hf.inverse h hp hc hi

end Star
end Audit
