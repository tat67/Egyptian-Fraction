import Audit.Packet
open Finset SemiprimeEgypt
namespace Audit.Exec

/-- Core prices used by the C++ entry point and the six additional tail prices. -/
def coreRates : List ℤ := [65000000000000,54000000000000,76000000000000]
def rates := coreRates ++
  [45000000000000,35000000000000,25000000000000,17000000000000,10000000000000,87000000000000]

def priceFloor : ℤ := 10000000000000

theorem floor_ok : (upper (2*503) : ℤ) ≤ priceFloor ∧ (upper (79*79) : ℤ) ≤ priceFloor ∧
    (∀ a ∈ rates, priceFloor ≤ a) ∧ (∀ a ∈ coreRates, priceFloor ≤ a) := by decide +kernel

theorem large_rate {a : ℤ} {p q : ℕ} (ha : priceFloor ≤ a) (hp : 79 ≤ p) (hq : 79 ≤ q) :
    (upper (p*q) : ℤ) ≤ a :=
  (Int.ofNat_le.mpr (upper_anti (by decide : 0 < 79*79) (Nat.mul_le_mul hp hq))).trans
    (floor_ok.2.1.trans ha)

def half (a : ℤ) (p q : ℕ) : ℤ :=
  let total := score a (p*q)
  if q < p then total.tdiv 2 else if p < q then total - total.tdiv 2 else 0

def initialWeights (n : ℕ) (a : ℤ) : Sheet :=
  Array.ofFn fun p : Fin n => Array.ofFn fun q : Fin n => half a p.val q.val

def atW (m : Sheet) (p q : ℕ) := fetch (lookup m p) q

def writeW (m : Sheet) (p q : ℕ) (x : ℤ) : Sheet :=
  m.setIfInBounds p ((lookup m p).setIfInBounds q x)

def transfer (m : Sheet) (p q : ℕ) (yes no : ℤ) : Sheet :=
  let pair := move (atW m p q) (atW m q p) yes no
  writeW (writeW m p q pair.1) q p pair.2

def advantage (p v : ℕ) (w : ℤ) (f g : Row) : ℤ × ℤ :=
  (List.range p).foldl (fun z i =>
    (max z.1 (fetch f i + fetch g ((2*p-i-v)%p) + w),
     max z.2 (fetch f i + fetch g ((p-i)%p)))) (-(U:ℤ)*30,-(U:ℤ)*30)

def reverseDP (p : ℕ) (w : Sheet) : List ℕ → Row × List (ℕ × Row)
  | [] => (Array.ofFn fun i : Fin p => if i.val = 0 then 0 else -(U:ℤ)*20,[])
  | j::js =>
    let g := reverseDP p w js
    let r := if p=j then g.1 else bump p (inv p j) (atW w p j) g.1
    (r,(j,g.1)::g.2)

def forwardDP (p : ℕ) : List (ℕ × Row) → Sheet → Row → Sheet
  | [],w,_ => w
  | (j,g)::xs,w,f =>
    if p=j then forwardDP p xs w f else
    let v := inv p j
    let adv := advantage p v (atW w p j) f g
    let w' := transfer w p j adv.1 adv.2
    forwardDP p xs w' (bump p v (atW w' p j) f)

def turn (ps : List ℕ) (baseRows : Sheet) (w : Sheet) (p : ℕ) :=
  forwardDP p (reverseDP p w ps).2 w (lookup baseRows p)

def rounds (ps : List ℕ) (baseRows : Sheet) : ℕ → Sheet → Sheet
  | 0,w => w
  | k+1,w => rounds ps baseRows k (ps.foldl (turn ps baseRows) w)

def balance (q : ℕ) (a : ℤ) (baseRows : Sheet) : Sheet :=
  rounds (desc (q+1)).reverse baseRows 15 (initialWeights (q+1) a)

/-- Keep consistency compulsory even with an alternative proposal engine. -/
def mirror (a : ℤ) (w : Sheet) (p q : ℕ) :=
  if p < q then atW w p q else score a (p*q) - atW w q p

theorem mirror_eq (a : ℤ) (w : Sheet) {p q : ℕ} (h : p < q) :
    mirror a w p q + mirror a w q p = score a (p*q) := by
  rw [mirror,mirror,ite_eq_left h,ite_eq_right h.not_gt, Nat.mul_comm q p]
  omega

def allLow (a : ℤ) (p q : ℕ) : ℤ := if p < q then score a (p*q) else 0

theorem allLow_eq (a : ℤ) {p q : ℕ} (h : p < q) :
    allLow a p q + allLow a q p = score a (p*q) := by simp [allLow,h,h.not_gt]

theorem conserved {t : ℕ} {F : SetN} {es : List Edge} (h : Pieces t F es)
    {a : ℤ} {w : Weights} (hw : ∀ p q : ℕ, p < q → w p q + w q p = score a (p*q)) :
    Conserves a w es := fun _ hi => hw _ _ (h.shape _ hi).2.2.1

end Audit.Exec
