import Audit.Track
open Finset SemiprimeEgypt
namespace Audit.Exec

variable {S B W : SetN} {t q p : ℕ} {a : Active} {b : List ℕ}

theorem mul_set (b : List ℕ) (q : ℕ) : (b.map (· * q)).toFinset = Star.block b.toFinset q := by
  ext i
  simp [Star.block]

theorem block_card (hq : q.Prime) (hd : b.Nodup) :
    (Star.block b.toFinset q).card = b.length := by
  rw [Star.block,card_image_of_injective _ (fun _ _ h => Nat.mul_right_cancel hq.pos h),
    List.toFinset_card_of_nodup hd]

theorem block_debt (hs : Inside S q) (hq : q.Prime) (hd : b.Nodup) :
    need (S ∪ Star.block b.toFinset q) = need S - ((b.map (· * q)).map upper).sum := by
  have hn : (b.map (· * q)).Nodup :=
    hd.map (fun _ _ h => Nat.mul_right_cancel hq.pos h)
  rw [need,need,sum_union (hs.disjoint _ hq),← mul_set,List.sum_toFinset _ hn,
    Nat.cast_list_sum,List.map_map]
  simp only [List.map_map,Function.comp_def,sub_add_eq_sub_sub]

theorem Tracks.pool_small (h : Tracks S t a) (ht : t ≤ q) :
    a.ps.toFinset ⊆ primes q := by
  intro i hi
  obtain ⟨⟨hp,hl⟩,_⟩ := h.mem.mp (List.mem_toFinset.mp hi)
  exact mem_primes.mpr ⟨hp,hl.trans_le ht⟩

theorem Tracks.aux_live (h : Tracks S t a) (hs : Inside S t) (ht : t ≤ q) (hq : q.Prime)
    (hb : b.toFinset ⊆ primes q) (hd : b.Nodup) :
    (evolve a q b).ps.toFinset = act (S ∪ Star.block b.toFinset q) (q+1) := by
  let L := a.ps ++ without b a.ps
  have hu : L.toFinset = a.ps.toFinset ∪ b.toFinset := append_set _ _
  have hx : L.toFinset ⊆ primes q := hu ▸ union_subset (h.pool_small ht) hb
  let T := S ∪ Star.block b.toFinset q
  let v := Exec.update a.r q b
  change ((L ++ [q]).filter (fun i => v i != 0)).toFinset = act T (q+1)
  ext i
  simp only [List.toFinset_filter,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,
    mem_filter,mem_union,mem_insert,notMem_empty,or_false,bne_iff_ne,mem_act]
  have rem : i.Prime → v i = (due T i).val :=
    fun hi => h.update (hs.mono ht) hb hq hd hi
  constructor
  · rintro ⟨hi,hn⟩
    have hp : i.Prime ∧ i < q+1 := by
      rcases hi with hi|rfl
      · obtain ⟨h1,h2⟩ := mem_primes.mp (hx hi)
        exact ⟨h1,by omega⟩
      · exact ⟨hq,by omega⟩
    exact ⟨hp,fun hz => hn (by rw [rem hp.1,hz,ZMod.val_zero])⟩
  · rintro ⟨⟨hp,hl⟩,hn⟩
    refine ⟨?_,by rw [rem hp,Ne,ZMod.val_eq_zero]; exact hn⟩
    by_cases he : i = q
    · exact Or.inr he
    left
    rw [hu,h.live,← hs.skip ht]
    by_cases hi : i ∈ b.toFinset
    · exact mem_union_right _ hi
    have hh : due T i = due S i := by
      unfold T
      rw [
        due_low (hs.mono ht) hb hq hp (by omega),ite_eq_right hi]
    exact mem_union_left _ (mem_act.mpr ⟨⟨hp,by omega⟩,hh ▸ hn⟩)

theorem Tracks.evolve (h : Tracks S t a) (hs : Inside S t) (ht : t ≤ q) (hq : q.Prime)
    (hb : b.toFinset ⊆ primes q) (hd : b.Nodup) :
    Tracks (S ∪ Star.block b.toFinset q) (q+1) (Exec.evolve a q b) := by
  have hn : ((a.ps ++ without b a.ps) ++ [q]).Nodup := by
    refine List.nodup_append.mpr ⟨append_fresh h.nodup hd,by simp,?_⟩
    intro i hi j hj
    rw [List.mem_singleton.mp hj]
    have hu := List.mem_toFinset.mpr hi
    rw [append_set] at hu
    exact (mem_primes.mp (union_subset (h.pool_small ht) hb hu)).2.ne
  refine ⟨?_,?_,?_,hn.filter _,h.aux_live hs ht hq hb hd,
    fun _ hp => h.update (hs.mono ht) hb hq hd hp⟩
  · simp only [Exec.evolve,List.toFinset_append,mul_set,h.terms,union_comm]
  · simp only [Exec.evolve,h.count,card_union_of_disjoint ((hs.mono ht).disjoint _ hq),
      block_card hq hd]
  · simp only [Exec.evolve,h.debt,block_debt (hs.mono ht) hq hd]

/-- Cost of an entire row, before activating q itself. -/
theorem block_spend (hs : Inside S q) (hq : q.Prime) (hb : B ⊆ primes q) :
    (S ∪ Star.block B q).card + (act (S ∪ Star.block B q) q).card =
      S.card + (act S q).card + ∑ p ∈ B, spend p q (due S p).val := by
  induction B using Finset.induction_on with
  | empty => simp [Star.block]
  | @insert i B hi ih =>
    have hu : B ⊆ primes q := (subset_insert _ _).trans hb
    obtain ⟨hp,hl⟩ := mem_primes.mp (hb (mem_insert_self _ _))
    have hn : i*q ∉ S ∪ Star.block B q := by
      intro hm
      rcases mem_union.mp hm with he|he
      · exact hs.ne hq le_rfl he
      obtain ⟨j,hj,hje⟩ := mem_image.mp he
      exact hi (Nat.mul_right_cancel hq.pos hje ▸ hj)
    have he : S ∪ Star.block (insert i B) q = insert (i*q) (S ∪ Star.block B q) := by
      rw [Star.block,image_insert,union_insert]
      rfl
    rw [he,spend_exact hp hq hl hn,due_low hs hu hq hp hl,ite_eq_right hi,ih hu,sum_insert hi]
    omega

theorem needed_budget (hs : Inside S t) (ht : t ≤ q) (hq : q.Prime) (h : Ext S W)
    (hw : Beyond W q) (hb : B ⊆ primes q) (hr : Star.block B q ⊆ W) :
    (∑ p ∈ B, spend p q (due S p).val) ≤ spare S t := by
  have hh := (h.shift hr).act_bound (hw.subset sdiff_subset)
  rw [block_spend (hs.mono ht) hq hb,hs.skip ht] at hh
  unfold spare
  omega

end Audit.Exec
