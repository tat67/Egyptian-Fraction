import Audit.Core

open Finset SemiprimeEgypt
namespace Audit.Exec

def tailOffer (q : ℕ) (a : ℤ) : Offer :=
  let m := start (q+1) a q
  offer (q+1) a (assemble a (allLow a) m (strip q))

def tailBatches : ℕ → ℕ → List Batch
  | 0,_ => []
  | k+1,q => if q.Prime then ⟨q,rates.map (tailOffer q)⟩ :: tailBatches k (q+1)
    else tailBatches k (q+1)

abbrev DirectFn := ℕ → Next

def runTail (go : DirectFn) (lastPrime : ℕ) : List Batch → Next
  | [] => go lastPrime
  | b::bs => fun s k =>
    if 48 < s.count + k || s.debt < -48 then [] else
    if k = 0 then (if s.debt ≤ 0 then [∅] else []) else
    if s.count + k = 48 then go b.q s k else
    useOffers true (hand b.q (runTail go lastPrime bs)) b.options s k

def TailOK (cap t : ℕ) (f : Next) : Prop :=
  ∀ S s, Represents S cap s → Inside S t → Legal S → Exact S t (f s (act S t).card)

def GoodDirect (cap : ℕ) (go : DirectFn) : Prop :=
  ∀ t, 79 ≤ t → t ≤ cap → TailOK cap t (go t)

variable {q t cap n stop : ℕ} {S : SetN} {s : Node} {f : Next} {go : DirectFn}

theorem tail_sound (ht : 79 ≤ q) (hq : q.Prime) {a : ℤ} (ha : a ∈ rates) :
    Sound (q+1) ∅ (strip q) (tailOffer q a) := by
  have hx := floor_ok.2.2.1 a ha
  have hl := ht.trans (Nat.le_succ _)
  exact ⟨a,allLow a,start (q+1) a q,
    start_ok (allLow a) (floor_ok.1.trans hx) (large_rate hx hl hl)
      (Or.inr (large_rate hx ht hl)),
    conserved (tail_window hq).toPieces (fun _ _ => allLow_eq a),rfl⟩

theorem TailOK.pass (h : TailOK cap (q+1) f) (hq : q.Prime) :
    NextOK cap (q+1) ∅ (primes q) (hand q f) := by
  intro S u hd
  have he := h S u hd.rep hd.inside hd.legal
  rw [head_count S hq, ← hd.here.flag (mem_primes.mpr ⟨hq,by omega⟩)] at he
  exact he.at_empty

theorem TailOK.skip (h : TailOK cap (q+1) f) (hn : ¬ q.Prime) : TailOK cap q f := by
  intro T u hu hs hl
  have he := h T u hu (hs.mono (Nat.le_succ _)) hl
  rw [hs.skip (Nat.le_succ _)] at he
  exact ⟨he.raw,fun V => (he.spec V).trans (and_congr_right fun _ => (composite_skip hn).symm)⟩

theorem on_column (hq : q.Prime) (hs : Inside S q) (hl : Legal S)
    (hv : Represents S cap s) (hc : q+1 ≤ cap) :
    Ready cap (q+1) (covered ∅ (strip q)) S s := by
  refine ⟨hc,hv,hl,hs.mono (Nat.le_succ _),?_⟩
  rw [cover_eq,strip_eq,disjoint_right]
  intro d hd
  obtain ⟨p,_,rfl⟩ := ((column_ok hq).2 d).mp (List.mem_toFinset.mp hd)
  exact hs.ne hq le_rfl

theorem from_column (hq : q.Prime) {l : Paths}
    (h : ExactAt S (q+1) (covered ∅ (strip q)) l) : Exact S q l := by
  rw [cover_eq,strip_eq] at h
  exact ⟨h.raw,fun V => (h.spec V).trans (and_congr_right
    fun he => current_open (column_ok hq) hq he.right)⟩

theorem run_tail_ok (ht : 79 ≤ t) (hn : t + n = stop) (hc : stop ≤ cap)
    (hg : GoodDirect cap go) : TailOK cap t (runTail go stop (tailBatches n t)) := by
  induction n generalizing t with
  | zero =>
    rw [Nat.add_zero] at hn
    subst t
    exact hg stop ht hc
  | succ n ih =>
    have hi := ih (t := t+1) (by omega) (by omega)
    rw [tailBatches]
    split
    · next hp =>
      intro T u hu hs hl
      rw [runTail]
      dsimp only
      split
      · next hbad =>
        apply Exact.fail
        rw [hu.count,hu.debt] at hbad
        unfold Safe
        simp only [Bool.or_eq_true,decide_eq_true_eq] at hbad
        omega
      next hsaf =>
        have hv : Safe T t := by
          rw [hu.count,hu.debt] at hsaf
          unfold Safe
          simp only [Bool.or_eq_true,decide_eq_true_eq] at hsaf
          omega
        split
        · next hz =>
          rw [hu.debt]
          exact Exact.report hs hl ht hv (card_eq_zero.mp hz)
        split
        · exact hg _ ht (by omega) T u hu hs hl
        apply from_column hp
        refine offers_ok (by omega) (on_column hp hs hl hu (by omega))
          (tail_window hp) (by simp [rates,coreRates]) ?_ (hi.pass hp)
        intro o hm
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
        exact tail_sound ht hp ha
    · exact hi.skip ‹_›

/-- Allocate an exact prefix plus zero storage for the suffix. -/
def pad (s : Node) (t cap : ℕ) :=
  {s with rem := Array.ofFn fun i : Fin cap => if i.val < t then s.atP i.val else 0}

theorem pad_ok (h : Represents S t s) (hs : Inside S t) (cap : ℕ) :
    Represents S cap (pad s t cap) := by
  refine ⟨by simp [pad],h.terms,h.count,h.debt,?_⟩
  intro i hi
  obtain ⟨hp,hlt⟩ := mem_primes.mp hi
  rw [Node.atP,pad]
  dsimp only
  rw [read_tab _ _ hlt]
  by_cases hh : i < t
  · exact (ite_eq_left hh).trans (h.rem i (mem_primes.mpr ⟨hp,hh⟩))
  · simp [hh,hs.due hp (le_of_not_gt hh)]

def connect (cap t : ℕ) (f : Next) : Next := fun u k => f (pad u t cap) k

theorem connect_ok (h : TailOK cap t f) : NextOK t t ∅ (primes t) (connect cap t f) := by
  intro S u hd
  exact (h S _ (pad_ok hd.rep hd.inside cap) hd.inside hd.legal).at_empty

def engine (t : ℕ) (go : DirectFn) : Paths :=
  stage t (connect 503 t (runTail go 503 (tailBatches (503-t) t)))

theorem engine_ok (ht : 79 ≤ t) (hc : t ≤ 503) (hg : GoodDirect 503 go) :
    (engine t go).Nodup ∧ ∀ T, T ∈ engine t go ↔ Target T :=
  stage_exact ht (connect_ok (run_tail_ok ht (by omega : t + (503-t) = 503) le_rfl hg))

end Audit.Exec
