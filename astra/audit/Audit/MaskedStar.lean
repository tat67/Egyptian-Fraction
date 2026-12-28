import Audit.MaskBlocks
import Audit.StarCode

namespace Audit.Cpp
open Bitmap Exec

theorem add_bit (i : ℕ) (xs : List ℕ) :
    mask xs ||| (1 <<< i) = mask (i::xs) := by
  simp [Nat.shiftLeft_eq, mask, Nat.or_comm]

/-- The index-to-prime conversion commutes with deleting a block. -/
theorem without_map {xs b : List ℕ} {f : ℕ → ℕ} (hb : b ⊆ xs)
    (hf : Set.InjOn f {i | i ∈ xs}) :
    without (xs.map f) (b.map f) = (without xs b).map f := by
  rw [without,List.filter_map,without]
  congr 1
  apply List.filter_congr
  intro p hp
  have hh : f p ∈ b.map f ↔ p ∈ b := by
    constructor
    · intro hm
      obtain ⟨q,hq,e⟩ := List.mem_map.mp hm
      rwa [← hf (hb hq) hp e]
    · exact List.mem_map_of_mem
  simp [-List.mem_map,hh]

/-- Mathematical mask-based partition search. The local block is read in
descending index order for compatibility with the list-based gate. -/
def maskPaths (c : Array Bool) (t D : ℕ) (r : Demand) (n : ℕ) (f : ℕ → ℕ) :
    ℕ → ℕ → List ℕ → Paths
  | 0,m,_ => if m = 0 then [∅] else []
  | k+1,m,seen => if m = 0 then [∅] else if clearLow m = 0 then [] else
    let i := m.log2
    let opts := m ^^^ (1 <<< i)
    (blockChoices n opts).flatMap fun ys =>
      let ids := i::ys
      let b := ids.map f
      if gate c t D r seen b then
        let q := label D r b
        (maskPaths c t D r n f k (m ^^^ mask ids) (q::seen)).map (blockOf b q ∪ ·)
      else []

set_option maxHeartbeats 900000 in
theorem maskPaths_perm {c : Array Bool} {t D k n : ℕ} {r : Demand}
    {f : ℕ → ℕ} {xs seen : List ℕ}
    (hs : xs.Pairwise (· > ·)) (hn : xs.length ≤ n)
    (hf : Set.InjOn f {i | i ∈ xs}) :
    (maskPaths c t D r n f k (mask xs) seen).Perm
      (starPaths c t D r k (xs.map f) seen) := by
  induction k generalizing xs seen with
  | zero =>
    cases xs with
    | nil => simp [maskPaths,starPaths,mask]
    | cons i l => simp [maskPaths,starPaths,mask_nonzero]
  | succ k ih =>
    match xs with
    | [] => simp [maskPaths,starPaths,mask]
    | [i] =>
      rw [maskPaths,ite_eq_right (mask_nonzero _ _),ite_eq_left ((singleton_desc hs).mpr rfl)]
      simp [starPaths]
    | i::j::xs =>
      have hp := List.pairwise_cons.mp hs
      have hn' : (j::xs).length ≤ n := Nat.le_of_succ_le hn
      rw [maskPaths,ite_eq_right (mask_nonzero _ _),
        ite_eq_right (mt (singleton_desc hs).mp (by simp))]
      dsimp only
      rw [highest_set hp.1,clear_peak hp.1,List.map_cons,List.map_cons,starPaths]
      rw [← @List.map_cons _ _ f j xs, List.sublists_map, List.flatMap_map]
      apply (all_blocks hp.2 hn').flatMap
      intro ys hy
      have hb := (sub_choice hp.2 hn' hy).cons_cons i
      have sub : (without (i::j::xs) (i::ys)).Sublist (i::j::xs) := List.filter_sublist
      dsimp only
      rw [xor_remove hb.subset, ← @List.map_cons _ _ f i (j::xs),← @List.map_cons _ _ f i ys,
          without_map hb.subset hf]
      split
      · exact (ih (hs.sublist sub) (sub.length_le.trans hn)
            (hf.mono fun _ hm => sub.subset hm)).map _
      · exact List.Perm.refl _

def atIndex (v : List ℕ) (i : ℕ) : ℕ := if h : i < v.length then v[i] else 0

theorem index_inj {v : List ℕ} (h : v.Nodup) :
    Set.InjOn (atIndex v) {i | i ∈ (List.range v.length).reverse} := by
  intro i hi j hj he
  simp only [Set.mem_ofPred_eq,List.mem_reverse,List.mem_range] at hi hj
  rw [atIndex,dite_eq_left hi,atIndex,dite_eq_left hj] at he
  exact h.getElem_inj_iff.mp he

theorem index_map (v : List ℕ) :
    (List.range v.length).map (atIndex v) = v := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_map,List.getElem_range,atIndex,dite_eq_left hi']

def maskStars (c : Array Bool) (t : ℕ) (r : Demand) (v : List ℕ) : Paths :=
  maskPaths c t v.prod r v.length (atIndex v) v.length ((1 <<< v.length)-1) []

theorem maskStars_perm {v : List ℕ} (h : v.Nodup) (c : Array Bool) (t : ℕ) (r : Demand) :
    (maskStars c t r v).Perm (stars c t r v) := by
  have hs : (List.range v.length).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr List.pairwise_lt_range
  have hh := maskPaths_perm (c:=c) (t:=t) (D:=v.prod) (r:=r) (k:=v.length)
    (seen:=[]) hs (show (List.range v.length).reverse.length ≤ v.length by simp) (index_inj h)
  rw [mask_reverse,full_mask,List.map_reverse,index_map] at hh
  simpa only [maskStars,stars,Nat.shiftLeft_eq,one_mul] using hh

end Audit.Cpp
