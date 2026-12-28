import Audit.Engine
open Finset SemiprimeEgypt
namespace Audit.Exec

abbrev Part := ℕ × Row
structure Offer where
  rate : ℤ
  cells : List Part
  data : List Move
deriving Inhabited

def offer (t : ℕ) (a : ℤ) (b : Packet) : Offer :=
  ⟨a,(desc t).reverse.map (fun i => (i,lookup b.top i)),b.data⟩

def gather (s : Node) : List Part → ℤ → ℤ
  | [],r => r
  | (p,y)::xs,r => gather s xs (r+fetch y (s.atP p))

@[inline] def initial (o : Offer) (s : Node) :=
  gather s o.cells (o.rate * (48 - (s.count : ℤ)) - s.debt)

/-- Keep the first minimizer. A failed (negative) bound returns immediately. -/
def pick (s : Node) : List Offer → Offer → ℤ → Offer × ℤ
  | [],best,z => (best,z)
  | o::os,best,z =>
    if z < 0 then (best,z) else
    let v := initial o s
    if v < z then pick s os o v else pick s os best z

def useOffers (mode : Bool) (finish : Next) (offers : List Offer) (s : Node) (k : ℕ) : Paths :=
  match offers with
  | [] => []
  | b::bs =>
    let result := pick s bs b (initial b s)
    loop mode finish result.1.data s k result.2

def Sound (t : ℕ) (F : SetN) (es : List Edge) (o : Offer) : Prop :=
  ∃ a w m, Valid t F a w m ∧ Conserves a w es ∧ o = offer t a (assemble a w m es)

variable {cap t : ℕ} {F P S : SetN} {s : Node} {es : List Edge} {b : Offer}
  {os : List Offer} {m : Sheet} {mode : Bool} {finish : Next}

theorem gather_eq (h : Represents S t s) (m : Sheet) (xs : List ℕ) (acc : ℤ)
    (hd : xs.Nodup) (hl : ∀ p ∈ xs, p ∈ primes t) :
    gather s (xs.map (fun p => (p,lookup m p))) acc = acc + ∑ p ∈ xs.toFinset, level m S p := by
  induction xs generalizing acc with
  | nil => simp [gather]
  | cons p ps ih =>
    obtain ⟨hx,hy⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, gather,ih _ hy (fun i hi => hl _ (List.mem_cons_of_mem _ hi)),
        List.toFinset_cons,sum_insert (by simpa using hx),h.rem p (hl p List.mem_cons_self),
        level,add_assoc]

theorem desc_set (t : ℕ) : (desc t).reverse.toFinset = primes t := by ext; simp

theorem initial_eq (h : Represents S t s) (a : ℤ) (p : Packet) :
    initial (offer t a p) s = amount a t p.top S := by
  dsimp only [initial,offer]
  rw [gather_eq h p.top _ _ (List.nodup_reverse.mpr (nodup_desc t))
      (by intro i hi;simpa using hi),desc_set,h.count,h.debt]
  rfl

theorem pick_exact (s : Node) (os : List Offer) (b : Offer) :
    (pick s os b (initial b s)).1 ∈ b::os ∧
    (pick s os b (initial b s)).2 = initial (pick s os b (initial b s)).1 s := by
  induction os generalizing b with
  | nil => simp [pick]
  | cons o os ih =>
    rw [pick]
    split
    · simp
    dsimp only
    split
    · have hh := ih o
      exact ⟨List.mem_cons_of_mem _ hh.1,hh.2⟩
    · have hh := ih b
      refine ⟨?_,hh.2⟩
      exact (List.mem_cons.mp hh.1).elim (fun h => List.mem_cons.mpr (Or.inl h))
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

theorem pick_min (s : Node) (os : List Offer) (b : Offer)
    (hz : 0 ≤ (pick s os b (initial b s)).2) :
    ∀ x ∈ b::os, (pick s os b (initial b s)).2 ≤ initial x s := by
  induction os generalizing b with
  | nil => simp [pick]
  | cons o os ih =>
    rw [pick] at hz ⊢
    by_cases h0 : initial b s < 0
    · rw [ite_eq_left h0] at hz
      exact (h0.not_ge hz).elim
    simp only [ite_eq_right h0] at hz ⊢
    by_cases h : initial o s < initial b s
    · simp only [ite_eq_left h] at hz ⊢
      have hh := ih o hz
      exact fun x hx => (List.mem_cons.mp hx).elim
        (fun e => e.symm ▸ (hh o List.mem_cons_self).trans h.le) (hh x)
    · simp only [ite_eq_right h] at hz ⊢
      have hh := ih b hz
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h'
      · exact hh _ List.mem_cons_self
      rcases List.mem_cons.mp h' with rfl|h'
      · exact (hh b List.mem_cons_self).trans (le_of_not_gt h)
      · exact hh _ (List.mem_cons_of_mem _ h')

theorem offers_ok (ht : 0 < t) (hd : Ready cap t (covered F es) S s)
    (hh : Window t P mode F es) (hoes : os ≠ []) (ho : ∀ o ∈ os, Sound t F es o)
    (hn : NextOK cap t F P finish) :
    ExactAt S t (covered F es) (useOffers mode finish os s (countCost S P)) := by
  cases os with
  | nil => contradiction
  | cons b bs =>
    have hp := pick_exact s bs b
    obtain ⟨a,w,m,hv,hc,he⟩ := ho _ hp.1
    rw [useOffers]
    rw [hp.2,he,initial_eq hd.here]
    exact loop_ok ht hd hh hv hc hn

end Audit.Exec
