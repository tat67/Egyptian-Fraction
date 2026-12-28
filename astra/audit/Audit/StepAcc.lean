import Audit.Guards
import Audit.MaskBlocks

namespace Audit.Cpp
open Bitmap Exec

/-- Process a block in reverse order of insertion. The first insertion
sets both fields. Every later insertion needs at most one subtraction. -/
def accum (D : ℕ) (r : Demand) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | [p] => (D/p, D/p * r p)
  | p::q::xs =>
     let z := accum D r (q::xs)
     let w := D/p
     let f := z.2 + w*r p
     (z.1 + w, if D ≤ f then f-D else f)

theorem accum_eq {D : ℕ} {r : Demand} {l : List ℕ} (hd : 0 < D)
    (hw : ∀ p ∈ l, D/p * r p < D) : accum D r l = parts D r l := by
  induction l with
  | nil => simp [accum,parts]
  | cons p xs ih =>
    have hp := hw p List.mem_cons_self
    cases xs with
    | nil => simp [accum,parts,Nat.mod_eq_of_lt hp]
    | cons q xs =>
      rw [accum,ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))]
      simp only [parts,List.map_cons,List.sum_cons]
      rw [frac_once (Nat.mod_lt _ hd) hp, Nat.mod_add_mod]
      simp only [add_comm]

theorem parts_perm {l b : List ℕ} (h : l.Perm b) (D : ℕ) (r : Demand) :
    parts D r l = parts D r b := by
  rw [parts,parts,(h.map (fun i => D/i)).sum_eq,
    (h.map (fun i => D/i * r i)).sum_eq]

/-- The tests run by extend in the order of set bits of the block. -/
def accGate (c : Array Bool) (t : ℕ) (r : Demand) (seen decoded : List ℕ)
    (z : ℕ × ℕ) : Bool :=
  let q := z.1 / z.2
  decide (0 < z.2) && decide (z.2 ≤ z.1) && decide (t ≤ q) && z.1 % z.2 == 0 &&
    decoded.all (fun i => (q%i)*r i%i == 1) && !(seen.contains q) && testP c q

theorem accGate_eq {D : ℕ} {r : Demand} {l decoded : List ℕ} (hd : 0 < D)
    (hw : ∀ p ∈ l, D/p * r p < D) (h : decoded.Perm l)
    (c : Array Bool) (t : ℕ) (seen : List ℕ) :
    accGate c t r seen decoded (accum D r l) = gate c t D r seen l := by
  rw [accum_eq hd hw]
  simp only [accGate,gate,h.all_eq]

/-- Form the block by setting the pivot bit, followed by the
extensions in their insertion order. -/
def growMask (i : ℕ) : List ℕ → ℕ
  | [] => 1 <<< i
  | j::ys => growMask i ys ||| (1 <<< j)

theorem growMask_eq (i : ℕ) (ys : List ℕ) : growMask i ys = mask (i::ys) := by
  induction ys with
  | nil => exact one_shift i
  | cons j ys ih =>
    rw [growMask,ih]
    simp only [mask,Nat.shiftLeft_eq,one_mul,Nat.or_comm]
    rw [← Nat.or_assoc, Nat.or_comm (2^j) (2^i), Nat.or_assoc]

theorem acc_weight (D : ℕ) (r : Demand) (l : List ℕ) :
    (parts D r l).1 ≤ l.length * D := by
  induction l with
  | nil => simp [parts]
  | cons p l ih =>
    simp only [parts,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    exact (add_le_add (Nat.div_le_self D p) ih).trans_eq (add_comm _ _)

/-- Bound both intermediate additions, before subtracting D or
continuing to the next choice. -/
theorem accum_safe {D p : ℕ} {r : Demand} {l : List ℕ}
    (hd : 0 < D) (hD : D ≤ max128/64) (hl : l.length < 30)
    (hw : ∀ i ∈ p::l, D/i * r i < D) :
    (accum D r l).2 + D/p * r p ≤ max128 ∧
    (accum D r l).1 + D/p ≤ max128 := by
  rw [accum_eq hd (fun i h => hw i (List.mem_cons_of_mem _ h))]
  have hh := extend_guard hD (show (parts D r l).2 < D from Nat.mod_lt _ hd)
    (hw p List.mem_cons_self) (acc_weight D r l) (Nat.div_le_self D p) hl
  exact ⟨hh.1,hh.2.2.2⟩

end Audit.Cpp
