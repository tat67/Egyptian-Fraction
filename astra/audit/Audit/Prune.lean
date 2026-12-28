import Audit.Direct

open Finset SemiprimeEgypt
namespace Audit

def Internal (t d : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < t ∧ d = p*q

structure Limit (t : ℕ) (F : SetN) where
  fixed : SetN
  low : fixed ⊆ primes t
  apart : Sealed fixed F
  prices : List (Plan t F)

def Limit.ok {t : ℕ} {F : SetN} (b : Limit t F) (S : SetN) : Prop :=
  -48 ≤ need S ∧ S.card + (live S b.fixed).card ≤ 48 ∧
    ∀ a ∈ b.prices, 0 ≤ credit a S

abbrev Policy := ∀ (t : ℕ) (F : SetN), SetN → Limit t F

def trivialLimit (t : ℕ) (F : SetN) : Limit t F :=
  ⟨∅,empty_subset _,fun _ h => (notMem_empty _ h).elim,[]⟩

def plain : Policy := fun t F _ => trivialLimit t F

variable {S W F P : SetN} {t d p q : ℕ}

theorem OpenAt.sealed (h : OpenAt t F W) (hp : P ⊆ primes t) (hx : Sealed P F) :
    Sealed P W := by
  intro i hi j hj hm
  obtain ⟨h1,h2⟩ := mem_primes.mp (hp hi)
  obtain ⟨h3,h4⟩ := mem_primes.mp (hp hj)
  exact hx _ hi _ hj (h i j h1 h3 h2 h4 hm)

theorem Limit.sound (b : Limit t F) (ht : 0 < t) (h : Ext S W) (hw : OpenAt t F W) :
    b.ok S :=
  ⟨h.need.1,h.term_bound (fun _ hi => (mem_primes.mp (b.low hi)).1)
     (hw.sealed b.low b.apart),fun a _ => a.sound ht h hw⟩

theorem OpenAt.mono (h : OpenAt t F W) (hh : F ⊆ P) : OpenAt t P W :=
  fun a b ha hb at' bt hm => hh (h a b ha hb at' bt hm)

theorem Internal.legal (h : Internal t d) : IsSP d := by
  obtain ⟨p,q,hp,hq,hlt,_,hd⟩ := h
  exact ⟨p,q,hp,hq,hlt,hd⟩

theorem Internal.add (h : Internal t d) (hs : Inside S t) : Inside (insert d S) t := by
  intro e he r hr hm
  rcases mem_insert.mp he with rfl | he
  · obtain ⟨p,q,hp,hq,hlt,ht,rfl⟩ := h
    rcases prime_dvd_sp hp hq hr hm with hh|hh <;> omega
  · exact hs e he r hr hm

theorem Legal.add (h : Legal S) (hd : Internal t d) : Legal (insert d S) := by
  intro e he
  rcases mem_insert.mp he with rfl|he
  · exact hd.legal
  · exact h e he

theorem OpenAt.no (h : OpenAt t F W) (hi : Internal t d) (hn : d ∉ F) : d ∉ W := by
  obtain ⟨p,q,hp,hq,hlt,ht,rfl⟩ := hi
  exact fun hm => hn (h p q hp hq (hlt.trans ht) ht hm)

theorem Ext.pull (h : Ext (insert d S) W) (hn : d ∉ S) : Ext S (insert d W) := by
  constructor
  · rw [disjoint_insert_right]
    exact ⟨hn,(disjoint_insert_left.mp h.apart).2⟩
  · rw [union_insert,← insert_union]
    exact h.sol

theorem OpenAt.pick (h : OpenAt t F W) (d : ℕ) : OpenAt t (insert d F) (insert d W) := by
  intro p q hp hq ht ht' hm
  exact (mem_insert.mp hm).elim (fun he => mem_insert.mpr (Or.inl he))
    (fun he => mem_insert_of_mem (h p q hp hq ht ht' he))

theorem OpenAt.empty (h : OpenAt t ∅ W) : Beyond W t :=
  h.sealed (Subset.refl _) (fun _ _ _ _ hm => notMem_empty _ hm)

theorem core_stop (h : Ext S W) (hp : ∀ i ∈ P, Nat.Prime i) (hx : Sealed P W)
    (hm : d ∈ W) (hne : ∀ i ∈ P, ¬ i ∣ d) : S.card + (live S P).card < 48 := by
  have ht := (h.force hm).term_bound hp (fun i hi j hj he => hx i hi j hj (mem_of_mem_erase he))
  have he : live (insert d S) P = live S P := by
    apply filter_congr
    intro i hi
    rw [due_insert (fun hd => disjoint_left.mp h.apart hd hm),ite_eq_right (hne i hi),sub_zero]
  rw [he,card_insert_of_notMem (fun hd => disjoint_left.mp h.apart hd hm)] at ht
  omega

structure ExactAt (S : SetN) (t : ℕ) (F : SetN) (l : Paths) : Prop where
  raw : l.Nodup
  spec : ∀ V, V ∈ l ↔ Ext S V ∧ OpenAt t F V

theorem Exact.at_empty {l : Paths} (h : Exact S t l) : ExactAt S t ∅ l := by
  refine ⟨h.raw,fun V => ?_⟩
  rw [h.spec]
  exact and_congr_right fun _ => ⟨fun hh => hh.openAt,fun hh => hh.empty⟩

theorem ExactAt.reject {b : Limit t F} (ht : 0 < t) (hg : ¬ b.ok S) : ExactAt S t F [] :=
  ⟨by simp,fun _ => ⟨fun h => by contradiction,fun ⟨h,hw⟩ => (hg (b.sound ht h hw)).elim⟩⟩

end Audit
