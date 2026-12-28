import Audit.Window
open Finset SemiprimeEgypt
namespace Audit.Exec

structure Batch where
  q : ℕ
  options : List Offer
deriving Inhabited

def coreOffer (t q : ℕ) (qs : List ℕ) (a : ℤ) : Offer :=
  let b := start t a 0
  let w := mirror a (balance q a b)
  let m := (assemble a w b (blocks qs)).top
  offer t a (assemble a w m (strip q))

def coreBatches (t : ℕ) : List ℕ → List Batch
  | [] => []
  | q::qs => ⟨q,coreRates.map (coreOffer t q qs)⟩ :: coreBatches t qs

@[inline] def hand (q : ℕ) (next : Next) : Next :=
  fun s k => next s (k+flag (s.atP q))

def runCore (finish : Next) : List Batch → Next
  | [] => finish
  | b::bs => fun s k =>
    if 48 < s.count + k || s.debt < -48 then []
    else useOffers false (hand b.q (runCore finish bs)) b.options s k

def stage (t : ℕ) (finish : Next) := runCore finish (coreBatches t (desc t)) (seed t) 0

variable {t q cap : ℕ} {P S F : SetN} {s : Node} {qs : List ℕ} {finish : Next}

theorem core_sound (ht : 79 ≤ t) (hh : RangeOK t P (q::qs)) {a : ℤ} (ha : a ∈ coreRates) :
    Sound t (bank qs) (strip q) (coreOffer t q qs a) := by
  let b := start t a 0
  let w := mirror a (balance q a b)
  let m := (assemble a w b (blocks qs)).top
  have hx := floor_ok.2.2.2 _ ha
  have hb : Valid t ∅ a w b := start_ok w (floor_ok.1.trans hx) (large_rate hx ht ht) (Or.inl rfl)
  have hprior := hh.next.all
  have hcon : ∀ i j, i < j → w i j + w j i = score a (i*j) := fun _ _ => mirror_eq a _
  exact ⟨a,w,m,assemble_ok hb hprior (conserved hprior hcon),
    conserved hh.window.toPieces hcon,rfl⟩

theorem count_insert (S : SetN) (hn : q ∉ P) :
    countCost S (insert q P) = countCost S P + (if due S q = 0 then 0 else 1) := by
  rw [count_sum,count_sum,sum_insert hn,add_comm]

theorem NextOK.hand (h : NextOK cap t F (insert q P) finish)
    (hq : q ∈ primes t) (hn : q ∉ P) : NextOK cap t F P (Exec.hand q finish) := by
  intro T u hd
  rw [Exec.hand,hd.here.flag hq,← count_insert T hn]
  exact h T u hd

theorem core_ok (ht : 79 ≤ t) (hh : RangeOK t P qs)
    (hd : Ready cap t (bank qs) S s) (hn : NextOK cap t ∅ (primes t) finish) :
    ExactAt S t (bank qs) (runCore finish (coreBatches t qs) s (countCost S P)) := by
  induction qs generalizing P S s with
  | nil =>
    have he : P = primes t := by simpa using hh.total
    rw [he]
    exact hn _ _ hd
  | cons q qs ih =>
    rw [coreBatches,runCore]
    dsimp only
    split
    · next hbad =>
      have hv := hh.window
      have hfalse : ¬ ∃ W, Ext S W ∧ OpenAt t (bank (q::qs)) W := by
        rintro ⟨W,he,hw⟩
        rw [bank_step] at hw
        have hc := he.term_bound (P := P) (fun _ hi => (mem_primes.mp (hv.low hi)).1)
          (hw.sealed hv.low hv.sealed)
        simp [hd.rep.count,hd.rep.debt,countCost,Nat.not_lt.mpr hc,
          (not_lt.mpr he.need.1)] at hbad
      exact ⟨by simp,fun _ => ⟨fun h => by contradiction,fun h => (hfalse ⟨_,h⟩).elim⟩⟩
    · rw [bank_step] at hd ⊢
      have hx : NextOK cap t (bank qs) (insert q P) (runCore finish (coreBatches t qs)) :=
        fun _ _ hu => ih hh.next hu
      refine offers_ok (by omega) hd hh.window (by simp [coreRates]) ?_
        (hx.hand (hh.mem List.mem_cons_self) hh.free)
      intro o ho
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
      exact core_sound ht hh ha

theorem stage_exact (ht : 79 ≤ t) (hn : NextOK t t ∅ (primes t) finish) :
    (stage t finish).Nodup ∧ ∀ T, T ∈ stage t finish ↔ Target T := by
  have hd : Ready t t (bank (desc t)) ∅ (seed t) :=
    ⟨le_rfl,seed_ok _,by simp [Legal],by simp [Inside],disjoint_empty_left _⟩
  have hh := core_ok ht (first t) hd hn
  rw [show countCost ∅ ∅ = 0 by simp [countCost,live]] at hh
  refine ⟨hh.raw,fun T => ?_⟩
  change T ∈ runCore finish _ _ _ ↔ _
  rw [hh.spec,bank_eq]
  constructor
  · exact fun ⟨h,_⟩ => by simpa using h.sol
  · exact fun h => ⟨⟨disjoint_empty_left _,by simpa using h⟩,all_open h.1 t⟩

end Audit.Exec
