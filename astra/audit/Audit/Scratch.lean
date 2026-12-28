import Audit.Ranges
open Finset SemiprimeEgypt
namespace Audit.Exec

variable {p q n j k : ℕ} {a w : ℤ} {m : Sheet} {f g : Row}

def smallF (p : ℕ) (f : Row) := Bounded p (23*unitZ) f
def smallG (p : ℕ) (g : Row) := Bounded p (42*unitZ) g

theorem reverse_range (h : Balanced n a m) (hp : p < n)
    (l : List ℕ) (hl : ∀ i ∈ l, i < n) (hd : l.length ≤ 22) :
    Bounded p ((20+(l.length:ℤ))*unitZ) (reverseDP p m l).1 ∧
    ∀ u ∈ (reverseDP p m l).2, u.1 < n ∧ smallG p u.2 := by
  induction l with
  | nil =>
    rw [reverseDP]
    refine ⟨⟨by simp,?_⟩,by simp⟩
    intro i hi
    rw [fetch,read_tab _ _ hi]
    split <;> norm_num [unitZ,U]
  | cons j l ih =>
    have hj := hl _ List.mem_cons_self
    have hc : l.length ≤ 22 := by simp only [List.length_cons] at hd; omega
    obtain ⟨hb,ht⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) hc
    rw [reverseDP]
    dsimp only
    constructor
    · split
      · apply hb.mono
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one,unitZ,U]
        omega
      · apply (hb.bump constants.2.2.1.le (h.bound p j hp hj) _).mono
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one,unitZ,U]
        omega
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · refine ⟨hj,hb.mono ?_⟩
        unfold unitZ U
        omega
      · exact ht _ hu

def PairRange (v : ℤ × ℤ) := |v.1| ≤ 66*unitZ ∧ |v.2| ≤ 66*unitZ

theorem add_pair (hf : |a| ≤ 23*unitZ) {x y : ℤ}
    (hg : |x| ≤ 42*unitZ) (hh : |y| ≤ 42*unitZ) (hw : |w| ≤ unitZ)
    {v : ℤ × ℤ} (hv : PairRange v) :
    PairRange (max v.1 (a+x+w),max v.2 (a+y)) := by
  simp only [PairRange,abs_le] at *
  constructor <;> omega

theorem advantage_range (hf : smallF p f) (hg : smallG p g) (hw : |w| ≤ unitZ) (v : ℕ) :
    PairRange (advantage p v w f g) := by
  let step := fun (z : ℤ × ℤ) i =>
    (max z.1 (fetch f i + fetch g ((2*p-i-v)%p) + w), max z.2 (fetch f i + fetch g ((p-i)%p)))
  have hx : ∀ l : List ℕ, (∀ i ∈ l, i < p) → ∀ z, PairRange z → PairRange (l.foldl step z) := by
    intro l
    induction l with
    | nil => exact fun _ _ hz => hz
    | cons i is ih =>
      intro h z hz
      have hi := h i List.mem_cons_self
      have hp : 0 < p := by omega
      rw [List.foldl_cons]
      exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _
        (add_pair (hf.2 i hi) (hg.2 _ (Nat.mod_lt _ hp)) (hg.2 _ (Nat.mod_lt _ hp)) hw hz)
  exact hx (List.range p) (fun _ hi => List.mem_range.mp hi) _ (by unfold PairRange; decide)

def ShiftSafe (x y : ℤ) (v : ℤ × ℤ) :=
  let s := (v.1-v.2).tdiv 2
  Signed 64 (v.1-v.2) ∧ Signed 64 s ∧ Signed 64 (x-s) ∧ Signed 64 (y+s) ∧
  Signed 64 |x-s| ∧ Signed 64 |y+s|

theorem shift_range {x y : ℤ} (hx : |x| ≤ unitZ) (hy : |y| ≤ unitZ) {v : ℤ × ℤ}
    (hv : PairRange v) : ShiftSafe x y v := by
  have he : |(v.1-v.2).tdiv 2| ≤ 132*unitZ := by
    simp only [PairRange,abs_le] at *
    rw [Int.tdiv_eq_ediv,show Int.sign 2 = 1 by decide]
    split <;> norm_num [unitZ,U] at * <;> omega
  unfold ShiftSafe
  dsimp only
  simp only [PairRange,abs_le] at hx hy hv he
  have := constants.2.2.1
  refine ⟨word64 ?_,word64 ?_,word64 ?_,word64 ?_,word64 ?_,word64 ?_⟩ <;>
    simp only [abs_abs,abs_le] <;> omega

/-- Safety evidence at every actual forward step, including the transfer guard. -/
def PassSafe (p : ℕ) : List (ℕ × Row) → Sheet → Row → Prop
  | [],_,y => smallF p y
  | (j,g)::xs,w,f =>
    smallF p f ∧ smallG p g ∧
    if p=j then PassSafe p xs w f else
    let v := inv p j
    let z := advantage p v (atW w p j) f g
    let w' := transfer w p j z.1 z.2
    PairRange z ∧ ShiftSafe (atW w p j) (atW w j p) z ∧
      PassSafe p xs w' (bump p v (atW w' p j) f)

theorem pass_range (h : Balanced n a m) (hp : p < n) (l : List (ℕ × Row))
    (hl : ∀ u ∈ l, u.1 < n ∧ smallG p u.2)
    (hf : Bounded p ((1+(k:ℤ))*unitZ) f) (hk : k + l.length ≤ 22) :
    PassSafe p l m f := by
  have hs : smallF p f := by apply hf.mono; unfold unitZ U; omega
  induction l generalizing m f k with
  | nil => exact hs
  | cons x l ih =>
    obtain ⟨j,g⟩ := x
    obtain ⟨hj,hg⟩ := hl _ List.mem_cons_self
    have ht := fun u hu => hl u (List.mem_cons_of_mem (j,g) (l := l) hu)
    simp only [List.length_cons] at hk
    rw [PassSafe]
    refine ⟨hs,hg,?_⟩
    split
    · exact ih h ht hf (by omega) hs
    · next hn =>
      dsimp only
      let z := advantage p (inv p j) (atW m p j) f g
      have hh := advantage_range hs hg (h.bound p j hp hj) (inv p j)
      have ht' := h.transfer hp hj hn z.1 z.2
      have hy := hf.bump constants.2.2.1.le (ht'.bound p j hp hj) (inv p j)
      refine ⟨hh,shift_range (h.bound p j hp hj) (h.bound j p hj hp) hh,?_⟩
      apply ih (k := k+1) ht' ht (hy.mono ?_) (by omega) (hy.mono ?_) <;>
        simp only [Nat.cast_add,Nat.cast_one,unitZ,U] <;> omega

theorem balancing_arithmetic (ha : a ∈ coreRates) (ht : 79 ≤ q) (hq : q ≤ 83)
    (h : Balanced n a m) (hn : n ≤ q) (hp : p ∈ primes n) :
    PassSafe p (reverseDP p m (desc n).reverse).2 m (lookup (start q a 0) p) := by
  have hd := (Desc_le (hn.trans hq)).trans prime_dimensions.2.1.le
  have hh := (mem_primes.mp hp).2
  have hl : ∀ i ∈ (desc n).reverse, i < n :=
    fun _ hi => (mem_desc.mp (List.mem_reverse.mp hi)).2
  have hx := reverse_range h hh _ hl (by simpa using hd)
  have hb := start_range ha (mem_primes.mpr ⟨(mem_primes.mp hp).1,hh.trans_le hn⟩) ht
  apply pass_range (k := 0) h hh _ hx.2 (by simpa using hb)
  have hu := congrArg List.length (reverse_keys p m (desc n).reverse)
  simp only [List.length_map,List.length_reverse] at hu
  omega

end Audit.Exec
