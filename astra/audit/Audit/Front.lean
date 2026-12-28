import Audit.Spend
import Audit.StarRun
open Finset SemiprimeEgypt
namespace Audit

variable {S T W V B C : Finset ℕ} {t p q r : ℕ}

def row (W : Finset ℕ) (q : ℕ) := (primes q).filter (fun p => p*q ∈ W)
@[simp] theorem mem_row : p ∈ row W q ↔ (p.Prime ∧ p < q) ∧ p*q ∈ W := by simp [row]
theorem row_subset (W : Finset ℕ) (q : ℕ) : row W q ⊆ primes q := filter_subset _ _
theorem row_block (W : Finset ℕ) (q : ℕ) : Star.block (row W q) q ⊆ W := by
  intro d hd
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  exact (mem_row.mp hp).2

theorem Legal.first (h : Legal W) (hn : W.Nonempty) :
    ∃ q, Nat.Prime q ∧ Beyond W q ∧ (row W q).Nonempty := by
  classical
  have he : ∃ q, Nat.Prime q ∧ (row W q).Nonempty := by
    obtain ⟨d,hd⟩ := hn
    obtain ⟨p,q,hp,hq,hlt,rfl⟩ := h d hd
    exact ⟨q,hq,p,mem_row.mpr ⟨⟨hp,hlt⟩,hd⟩⟩
  refine ⟨Nat.find he,(Nat.find_spec he).1,?_,(Nat.find_spec he).2⟩
  intro i hi j hj hm
  obtain ⟨hip,hit⟩ := mem_primes.mp hi
  obtain ⟨hjp,hjt⟩ := mem_primes.mp hj
  have hne := (h.nbr hip ((mem_nbr hip.pos).mpr hm)).2
  rcases lt_or_gt_of_ne hne with hh|hh
  · rw [Nat.mul_comm] at hm
    exact hit.not_ge (Nat.find_min' he ⟨hip,j,mem_row.mpr ⟨⟨hjp,hh⟩,hm⟩⟩)
  · exact hjt.not_ge (Nat.find_min' he ⟨hjp,i,mem_row.mpr ⟨⟨hip,hh⟩,hm⟩⟩)

theorem Beyond.subset (h : Beyond W t) (hv : V ⊆ W) : Beyond V t :=
  fun _ hi _ hj hm => h _ hi _ hj (hv hm)

theorem Beyond.strip (hw : Beyond W q) (hl : Legal W) :
    Beyond (W \ Star.block (row W q) q) (q+1) := by
  intro i hi j hj hm
  obtain ⟨hip,hit⟩ := mem_primes.mp hi
  obtain ⟨hjp,hjt⟩ := mem_primes.mp hj
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hm
  have hne := (hl.nbr hip ((mem_nbr hip.pos).mpr hm)).2
  by_cases a : i = q
  · subst i
    rw [Nat.mul_comm] at hm hn
    exact hn (mem_image.mpr ⟨j,mem_row.mpr ⟨⟨hjp,by omega⟩,hm⟩,rfl⟩)
  by_cases b : j = q
  · subst j
    exact hn (mem_image.mpr ⟨i,mem_row.mpr ⟨⟨hip,by omega⟩,hm⟩,rfl⟩)
  exact (hw.low hip hjp (by omega) hm).not_gt (by omega)

theorem Ext.shift (h : Ext S W) (hb : B ⊆ W) : Ext (S ∪ B) (W \ B) := by
  constructor
  · rw [disjoint_union_left]
    exact ⟨h.apart.mono_right sdiff_subset,
      disjoint_left.mpr (fun _ h1 h2 => (mem_sdiff.mp h2).2 h1)⟩
  · rw [union_assoc,union_sdiff_of_subset hb]
    exact h.sol

theorem Ext.back (h : Ext (S ∪ B) V) (hd : Disjoint S B) : Ext S (B ∪ V) := by
  refine ⟨disjoint_union_right.mpr ⟨hd,(disjoint_union_left.mp h.apart).1⟩,?_⟩
  rw [← union_assoc]
  exact h.sol

theorem Legal.append (h : Legal S) (hb : B ⊆ primes q) (hq : q.Prime) :
    Legal (S ∪ Star.block B q) := by
  intro d hd
  rcases mem_union.mp hd with hm|hm
  · exact h _ hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨hip,hlt⟩ := mem_primes.mp (hb hp)
  exact ⟨p,q,hip,hq,hlt,rfl⟩

theorem Inside.block (h : Inside S q) (hb : B ⊆ primes q) (hq : q.Prime) :
    Inside (S ∪ Star.block B q) (q+1) := by
  intro d hd p hp hm
  rcases mem_union.mp hd with hv|hv
  · exact (h _ hv _ hp hm).trans (Nat.lt_succ_self _)
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
  obtain ⟨hip,hlt⟩ := mem_primes.mp (hb hr)
  rcases prime_dvd_sp hip hq hp hm with e|e <;> omega

theorem Inside.disjoint (h : Inside S q) (B : Finset ℕ) (hq : q.Prime) :
    Disjoint S (Star.block B q) := by
  rw [disjoint_right]
  intro d hd
  obtain ⟨p,_,rfl⟩ := mem_image.mp hd
  exact h.ne hq le_rfl

theorem block_subset (B : Finset ℕ) (hn : B.Nonempty) (hq : q.Prime) :
    (Star.block B q).Nonempty ∧ (Star.block B q).card = B.card := by
  refine ⟨hn.image _,card_image_iff.mpr ?_⟩
  exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hq.pos he

theorem Beyond.restore (h : Beyond V (q+1)) (B : Finset ℕ) (hq : q.Prime) :
    Beyond (Star.block B q ∪ V) q := by
  intro i hi j hj hm
  rcases mem_union.mp hm with hm|hm
  · obtain ⟨r,_,he⟩ := mem_image.mp hm
    have hd : q ∣ i*j := by rw [← he]; exact dvd_mul_left _ _
    obtain ⟨hip,hit⟩ := mem_primes.mp hi
    obtain ⟨hjp,hjt⟩ := mem_primes.mp hj
    rcases prime_dvd_sp hip hjp hq hd with h1|h1 <;> omega
  · exact h.mono (Nat.le_succ q) i hi j hj hm

theorem Beyond.decode (h : Beyond V (q+1)) (hb : B ⊆ primes q) (hq : q.Prime) :
    row (Star.block B q ∪ V) q = B := by
  ext i
  rw [mem_row]
  constructor
  · rintro ⟨⟨hip,hlt⟩,hm⟩
    rcases mem_union.mp hm with ha|ha
    · obtain ⟨j,hj,he⟩ := mem_image.mp ha
      rwa [← Nat.eq_of_mul_eq_mul_right hq.pos he]
    · exact (h i (mem_primes.mpr ⟨hip,by omega⟩) q
        (mem_primes.mpr ⟨hq,by omega⟩) ha).elim
  · exact fun hm => ⟨mem_primes.mp (hb hm),mem_union_left _ (mem_image_of_mem _ hm)⟩

theorem Beyond.disjoint (h : Beyond V (q+1)) (hb : B ⊆ primes q) (hq : q.Prime) :
    Disjoint (Star.block B q) V := by
  rw [disjoint_left]
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  obtain ⟨hip,hlt⟩ := mem_primes.mp (hb hi)
  exact h i (mem_primes.mpr ⟨hip,by omega⟩) q (mem_primes.mpr ⟨hq,by omega⟩)

theorem Beyond.minimal (h : Beyond W t) (hq : q.Prime) (hn : (row W q).Nonempty) :
    t ≤ q := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨⟨hip,hlt⟩,hm⟩ := mem_row.mp hi
  exact h.high hip hq hlt hm

end Audit
