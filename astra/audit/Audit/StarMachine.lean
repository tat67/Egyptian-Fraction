import Audit.MaskedStar
import Audit.StepAcc
open Finset

namespace Audit.Cpp
open Bitmap Exec

/-- A block is constructed in insertion order, read back in ascending
bit order and erased from the outer mask by XOR. The current seen list
is in stack order; only membership is tested. All words here are naturals. -/
def splitMask (c : Array Bool) (t D : ℕ) (r : Demand) (n : ℕ) (f : ℕ → ℕ) :
    ℕ → ℕ → List ℕ → Paths
  | 0,m,_ => if m = 0 then [∅] else []
  | k+1,m,seen => if m = 0 then [∅] else if clearLow m = 0 then [] else
    let i := m.log2
    let opts := m ^^^ (1 <<< i)
    (blockChoices n opts).flatMap fun ys =>
      let block := growMask i ys
      let readback := (bits n block).map f
      let z := accum D r ((ys ++ [i]).map f)
      if accGate c t r seen readback z then
        let q := z.1 / z.2
        (splitMask c t D r n f k (m ^^^ block) (q::seen)).map (blockOf readback q ∪ ·)
      else []

theorem bits_readback {n : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· > ·))
    (hn : xs.length ≤ n) (f : ℕ → ℕ) :
    ((bits n (mask xs)).map f).Perm (xs.map f) := by
  have he := congrArg List.reverse (decode_desc hs hn)
  rw [List.reverse_reverse] at he
  rw [he]
  exact (List.reverse_perm xs).map f

theorem block_perm {l b : List ℕ} (h : l.Perm b) (q : ℕ) :
    blockOf l q = blockOf b q := by
  have he : l.toFinset = b.toFinset := by
    ext i
    rw [List.mem_toFinset,List.mem_toFinset,h.mem_iff]
  rw [blockOf,blockOf,he]

set_option maxHeartbeats 1100000 in
theorem splitMask_eq {c : Array Bool} {t D k n : ℕ} {r : Demand}
    {f : ℕ → ℕ} {xs seen : List ℕ}
    (hs : xs.Pairwise (· > ·)) (hn : xs.length ≤ n)
    (hd : 0 < D) (hw : ∀ p ∈ xs.map f, D/p * r p < D) :
    splitMask c t D r n f k (mask xs) seen =
      maskPaths c t D r n f k (mask xs) seen := by
  induction k generalizing xs seen with
  | zero => rw [splitMask,maskPaths]
  | succ k ih =>
    cases xs with
    | nil => simp [splitMask,maskPaths,mask]
    | cons i xs =>
      have hp := List.pairwise_cons.mp hs
      have hn' : xs.length ≤ n := Nat.le_of_succ_le hn
      rw [splitMask,maskPaths,ite_eq_right (mask_nonzero _ _),
        ite_eq_right (mask_nonzero _ _)]
      split
      · rfl
      dsimp only
      rw [highest_set hp.1,clear_peak hp.1]
      apply List.flatMap_congr
      intro ys hy
      have hb := (sub_choice hp.2 hn' hy).cons_cons i
      have hread := bits_readback (hs.sublist hb) (hb.length_le.trans hn) f
      have hbuild : ((ys ++ [i]).map f).Perm ((i::ys).map f) :=
        (show (ys ++ [i]).Perm (i::ys) from List.perm_append_comm).map f
      have hh : ∀ p ∈ (ys ++ [i]).map f, D/p * r p < D :=
        fun p hm => hw p ((hb.map f).subset (hbuild.mem_iff.mp hm))
      have sub : (without (i::xs) (i::ys)).Sublist (i::xs) := List.filter_sublist
      rw [growMask_eq,accum_eq hd hh,parts_perm hbuild,
        xor_remove hb.subset,ih (hs.sublist sub) (sub.length_le.trans hn)
          (fun p hm => hw p ((sub.map f).subset hm))]
      simp only [accGate,gate,hread.all_eq,block_perm hread,label]
      rfl

def machineStars (c : Array Bool) (t : ℕ) (r : Demand) (v : List ℕ) : Paths :=
  splitMask c t v.prod r v.length (atIndex v) v.length ((1 <<< v.length)-1) []

theorem machineStars_perm {v : List ℕ} {r : Demand} (h : v.Nodup)
    (hr : ∀ p ∈ v, r p < p) (c : Array Bool) (t : ℕ) :
    (machineStars c t r v).Perm (stars c t r v) := by
  have hd : 0 < v.prod := Nat.pos_of_ne_zero (List.prod_ne_zero
    (fun h0 => Nat.not_lt_zero _ (hr 0 h0)))
  have hw : ∀ p ∈ (List.range v.length).reverse.map (atIndex v),
      v.prod/p * r p < v.prod := by
    rw [List.map_reverse,index_map]
    intro p hp
    rw [List.mem_reverse] at hp
    exact (star_weight hd (Nat.zero_le _ |>.trans_lt (hr _ hp))
      (List.dvd_prod hp) (hr _ hp)).2
  have hs : (List.range v.length).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr List.pairwise_lt_range
  have hh := splitMask_eq (c:=c) (t:=t) (k:=v.length) (seen:=[])
    hs (show (List.range v.length).reverse.length ≤ v.length by simp) hd hw
  rw [mask_reverse,full_mask] at hh
  apply List.Perm.trans _ (maskStars_perm h c t r)
  simp only [machineStars,maskStars,Nat.shiftLeft_eq,one_mul,hh,List.Perm.refl]

/-- No assumption about a successful search or its outputs is needed.
This is the mathematical model of the mask and accumulator control flow. -/
theorem machineStars_exact {c : Array Bool} {t : ℕ} {S : SetN}
    {v : List ℕ} {r : Demand}
    (hc : CacheOK c) (hs : Inside S t) (hl : Legal S) (ht : 79 ≤ t)
    (hz : S.card + (act S t).card = 48) (hd : v.Nodup) (he : v.toFinset = act S t)
    (hv : ∀ p ∈ act S t, r p = (due S p).val) : Exact S t (machineStars c t r v) := by
  have hr : ∀ p ∈ v, r p < p := by
    intro p hp
    have hm : p ∈ act S t := he ▸ List.mem_toFinset.mpr hp
    have : NeZero p := ⟨(mem_act.mp hm).1.1.ne_zero⟩
    rw [hv _ hm]
    exact ZMod.val_lt _
  have h := stars_ok hc hs hl ht hz hd he hv
  have hperm := machineStars_perm hd hr c t
  exact ⟨hperm.nodup_iff.mpr h.raw,fun W => hperm.mem_iff.trans (h.spec W)⟩

end Audit.Cpp
