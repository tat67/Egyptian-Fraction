import Audit.Evolve
open Finset SemiprimeEgypt
namespace Audit.Exec

variable {S W B : SetN} {t q p k : ℕ} {a : Active} {b d l : List ℕ}
  {r : Demand} {c : Array Bool}

def ZerosLast (r : Demand) (l : List ℕ) : Prop :=
  l.Pairwise (fun x y => r x = 0 → r y = 0)

theorem sub_frugal (h : b ∈ frugal q r l k) : b.Sublist l := by
  induction l generalizing b k with
  | nil => simp [frugal] at h; simp [h]
  | cons i l ih =>
    rw [frugal] at h
    split at h
    · simp at h; rw [h]; exact List.nil_sublist _
    dsimp only at h
    split at h
    · rcases List.mem_append.mp h with hh|hh
      · exact (ih hh).cons i
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
      exact (ih hb).cons_cons i
    · exact (ih h).cons i

theorem nodup_frugal (hl : l.Nodup) : (frugal q r l k).Nodup := by
  induction l generalizing k with
  | nil => simp [frugal]
  | cons i l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
    rw [frugal]
    split
    · simp
    dsimp only
    split
    · refine List.nodup_append.mpr ⟨ih hd,(ih hd).map (fun _ _ he => (List.cons.inj he).2 :
        Function.Injective (i::·)),?_⟩
      rintro x hx y hy rfl
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact hn ((sub_frugal hx).subset List.mem_cons_self)
    · exact ih hd

def chargeList (q : ℕ) (r : Demand) (b : List ℕ) := (b.map fun p => spend p q (r p)).sum

theorem frugal_reaches (hs : b.Sublist l) (hz : ZerosLast r l) (hc : chargeList q r b ≤ k) :
    b ∈ frugal q r l k := by
  induction l generalizing k b with
  | nil => simp at hs; simp [frugal,hs]
  | cons i l ih =>
    have hh := List.pairwise_cons.mp hz
    rw [frugal]
    split
    · next he =>
      rcases b with _|⟨p,b⟩
      · simp
      have hp : r p = 0 := by
        rcases List.mem_cons.mp (hs.subset List.mem_cons_self) with rfl|hm
        · exact he.1
        · exact hh.1 _ hm he.1
      have hh' : spend p q (r p) = 2 := by simp [spend,hp]
      simp only [chargeList,List.map_cons,List.sum_cons,hh'] at hc
      omega
    dsimp only
    rcases List.sublist_cons_iff.mp hs with hb|⟨b,rfl,hb⟩
    · have hu := ih hb hh.2 hc
      split
      · exact List.mem_append_left _ hu
      · exact hu
    · change spend i q (r i) + chargeList q r b ≤ k at hc
      rw [ite_eq_left (by omega : spend i q (r i) ≤ k)]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨b,ih hb hh.2 (by omega),rfl⟩)

theorem Tracks.zeros (h : Tracks S t a) (hs : Inside S t) (hc : CacheOK c) (ht : t ≤ q) :
    ZerosLast a.r (a.pool c q) := by
  have hz : ZerosLast a.r a.ps := h.nodup.imp_of_mem
    (fun hi _ _ he => (h.nonzero hi he).elim)
  rw [Active.pool]
  split
  · exact hz
  have hf : ∀ p ∈ without (upTo c q) a.ps, a.r p = 0 := by
    intro p hp
    obtain ⟨hm,hn⟩ := mem_without.mp hp
    have hh := List.mem_toFinset.mpr hm
    rw [hc.up] at hh
    obtain ⟨hpr,hl⟩ := mem_primes.mp hh
    rw [h.rem p hpr,ZMod.val_eq_zero]
    by_contra he
    have ha := mem_act.mpr ⟨⟨hpr,hl⟩,he⟩
    rw [hs.skip ht,← h.live] at ha
    exact hn (List.mem_toFinset.mp ha)
  exact List.pairwise_append.mpr ⟨hz,(without_nodup (up_nodup c q) _).imp_of_mem
    (fun _ hj _ _ => hf _ hj),fun _ _ _ hj _ => hf _ hj⟩

theorem Tracks.pool_nodup (h : Tracks S t a) (c : Array Bool) (q : ℕ) :
    (a.pool c q).Nodup := by
  rw [Active.pool]
  split
  · exact h.nodup
  · exact append_fresh h.nodup (up_nodup c q)

theorem Tracks.pool_set (h : Tracks S t a) (hc : CacheOK c) (ht : t ≤ q) :
    (a.pool c q).toFinset = if spare S t < 2 then act S t else primes q := by
  rw [Active.pool,h.room]
  split
  · exact h.live
  · rw [append_set,hc.up,union_eq_right.mpr (h.pool_small ht)]

theorem Tracks.cand_nodup (h : Tracks S t a) (c : Array Bool) (q : ℕ) :
    (candidates a c q).Nodup :=
  (nodup_frugal (h.pool_nodup c q)).filter _

theorem Tracks.cand_inj (h : Tracks S t a) (hb : b ∈ candidates a c q)
    (hd : d ∈ candidates a c q) (he : b.toFinset = d.toFinset) : b = d :=
  subEq (h.pool_nodup c q) (sub_frugal (List.mem_filter.mp hb).1)
    (sub_frugal (List.mem_filter.mp hd).1) he

theorem Tracks.cand (h : Tracks S t a) (hc : CacheOK c) (ht : t ≤ q)
    (hb : b ∈ candidates a c q) :
    b.Nodup ∧ b.toFinset.Nonempty ∧ b.toFinset ⊆ primes q := by
  obtain ⟨hm,hn⟩ := List.mem_filter.mp hb
  have hs := sub_frugal hm
  refine ⟨hs.nodup (h.pool_nodup c q),?_,(subSet hs).trans ?_⟩
  · simpa [nonempty_iff_ne_empty] using hn
  · rw [h.pool_set hc ht]
    split
    · rw [← h.live]
      exact h.pool_small ht
    · exact Subset.refl _

theorem Tracks.cand_covers (h : Tracks S t a) (hs : Inside S t) (hc : CacheOK c)
    (he : Ext S W) (hw : Beyond W q) (hv : Direct.Visit S t (q,row W q)) :
    ∃ b ∈ candidates a c q, b.toFinset = row W q := by
  have ht : t ≤ q := hv.1.2.1
  have hb : row W q ⊆ (a.pool c q).toFinset := by
    rw [h.pool_set hc ht]
    split
    · exact hv.2.2.2.2 ‹_›
    · exact row_subset _ _
  obtain ⟨b,hb,hu⟩ := realize hb
  have hd := hb.nodup (h.pool_nodup c q)
  refine ⟨b,List.mem_filter.mpr ⟨frugal_reaches hb (h.zeros hs hc ht) ?_,?_⟩,hu⟩
  · rw [chargeList,← List.sum_toFinset _ hd,hu,h.room]
    have heq : (∑ p ∈ row W q, spend p q (a.r p)) =
        ∑ p ∈ row W q, spend p q (due S p).val := by
      apply sum_congr rfl
      intro p hp
      rw [h.rem p (mem_row.mp hp).1.1]
    rw [heq]
    exact needed_budget hs ht hv.1.1 he hw (row_subset _ _) (row_block _ _)
  · have hn : b.toFinset.Nonempty := hu ▸ hv.2.2.1
    simpa [nonempty_iff_ne_empty] using hn

end Audit.Exec
