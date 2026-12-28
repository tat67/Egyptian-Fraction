import Audit.Lists
open Finset SemiprimeEgypt

namespace Audit.Exec

structure Frame (c : Array Bool) (S : SetN) (t : ℕ) (A : SetN) (r : Demand) : Prop where
  cache : CacheOK c
  small : A ⊆ primes t
  size : A.card < t
  rem : ∀ p ∈ A, r p = (due S p).val

variable {c : Array Bool} {S A B : SetN} {t i j k : ℕ} {l b seen : List ℕ} {r : Demand}

theorem Frame.parts (h : Frame c S t A r) (hd : b.Nodup) (hb : b.toFinset ⊆ A) :
    Exec.parts (Star.D A) r b = (Star.mass A b.toFinset,Star.frac S A b.toFinset) := by
  rw [Exec.parts,Star.mass,Star.frac,Star.raw,← List.sum_toFinset _ hd,← List.sum_toFinset _ hd]
  congr 2
  exact sum_congr rfl fun p hp => by rw [h.rem p (hb hp)]

theorem Frame.label (h : Frame c S t A r) (hd : b.Nodup) (hb : b.toFinset ⊆ A) :
    Exec.label (Star.D A) r b = Star.center S A b.toFinset := by
  rw [Exec.label,h.parts hd hb]
  rfl

theorem Frame.gate (h : Frame c S t A r) (hd : b.Nodup) (hb : b.toFinset ⊆ A) :
    Exec.gate c t (Star.D A) r seen b = true ↔
      Star.Gate S t A b.toFinset (Star.center S A b.toFinset) ∧
        Star.center S A b.toFinset ∉ seen.toFinset := by
  rw [Exec.gate,h.parts hd hb]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',
    List.all_eq_true,Bool.eq_false_iff,ne_eq,List.contains_iff_mem,List.mem_toFinset,h.cache _,Star.Gate,Star.center]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨ha,hb'⟩,ht⟩,hm⟩,hs⟩,hn⟩,hp⟩
    exact ⟨⟨ha,hb',ht,True.intro,hm,fun p hi => by
      rw [← h.rem p (hb (List.mem_toFinset.mpr hi))]
      exact hs p hi,hp⟩,hn⟩
  · rintro ⟨⟨ha,hb',ht,_,hm,hs,hp⟩,hn⟩
    exact ⟨⟨⟨⟨⟨⟨ha,hb'⟩,ht⟩,hm⟩,fun p hi => by
      rw [h.rem p (hb (List.mem_toFinset.mpr hi))]
      exact hs p hi⟩,hn⟩,hp⟩

def bags (c : Array Bool) (t D : ℕ) (r : Demand) (seen : List ℕ) (i : ℕ) (l : List ℕ) :=
  (l.sublists.map (i::·)).filter (gate c t D r seen)

theorem bag_nodup (hl : (i::l).Nodup) : (bags c t k r seen i l).Nodup :=
  ((List.nodup_sublists.mpr (List.nodup_cons.mp hl).2).map
    (fun _ _ he => (List.cons.inj he).2 : Function.Injective (i::·))).filter _

theorem Frame.bag (h : Frame c S t A r) (hl : (i::l).Nodup) (hr : (i::l).toFinset ⊆ A)
    (hm : b ∈ bags c t (Star.D A) r seen i l) :
    b.Sublist (i::l) ∧ Star.Ready S t A (i::l).toFinset seen.toFinset i b.toFinset ∧
      Exec.label (Star.D A) r b = Star.center S A b.toFinset := by
  obtain ⟨hx,hg⟩ := List.mem_filter.mp hm
  obtain ⟨x,hs,rfl⟩ := List.mem_map.mp hx
  have hb := (List.mem_sublists.mp hs).cons_cons i
  have hu := (subSet hb).trans hr
  exact ⟨hb,⟨subSet hb,by simp,(h.gate (hb.nodup hl) hu).mp hg⟩,h.label (hb.nodup hl) hu⟩

theorem Frame.bag_of_ready (h : Frame c S t A r) (hl : (i::l).Nodup)
    (hr : (i::l).toFinset ⊆ A) (hm : Star.Ready S t A (i::l).toFinset seen.toFinset i B) :
    ∃ b ∈ bags c t (Star.D A) r seen i l, b.toFinset = B := by
  have he : B.erase i ⊆ l.toFinset := by
    intro p hp
    obtain ⟨hne,hb⟩ := mem_erase.mp hp
    have hx := hm.1 hb
    rw [List.toFinset_cons] at hx
    exact (mem_insert.mp hx).resolve_left hne
  obtain ⟨x,hx,hf⟩ := realize he
  have hb : (i::x).toFinset = B := by rw [List.toFinset_cons,hf,insert_erase hm.2.1]
  refine ⟨i::x,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x,List.mem_sublists.mpr hx,rfl⟩,?_⟩,hb⟩
  rw [h.gate ((hx.cons_cons i).nodup hl) (by rw [hb]; exact hm.1.trans hr),hb]
  exact hm.2.2

theorem star_step (c : Array Bool) (t D : ℕ) (r : Demand) (k i j : ℕ) (xs seen : List ℕ) :
    starPaths c t D r (k+1) (i::j::xs) seen =
      (bags c t D r seen i (j::xs)).flatMap fun b =>
        (starPaths c t D r k (without (i::j::xs) b) (label D r b::seen)).map
          (blockOf b (label D r b) ∪ ·) := by
  rw [starPaths,bags,flat_filter,List.flatMap_map]

end Audit.Exec
