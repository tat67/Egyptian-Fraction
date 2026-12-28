import Audit.Tail
open Finset SemiprimeEgypt
namespace Audit.Exec

/-- A finite cache is only an accelerator. Large arguments retain an exact fallback. -/
def primeCache (n : ℕ) : Array Bool := Array.ofFn fun i : Fin n => decide (Nat.Prime i.val)
@[inline] def testP (c : Array Bool) (p : ℕ) :=
  if h : p < c.size then c[p] else decide p.Prime

def upTo (c : Array Bool) (n : ℕ) := (List.range n).filter (testP c)
def between (c : Array Bool) (lo hi : ℕ) :=
  (List.range' lo (hi+1-lo)).filter (testP c)

def activeList (c : Array Bool) (t : ℕ) (s : Node) :=
  (upTo c t).filter (fun p => s.atP p != 0)

abbrev Demand := ℕ → ℕ
def parts (D : ℕ) (r : Demand) (l : List ℕ) :=
  ((l.map fun i => D / i).sum, (l.map fun i => D / i * r i).sum % D)

def gate (c : Array Bool) (t D : ℕ) (r : Demand) (seen : List ℕ) (l : List ℕ) : Bool :=
  let z := parts D r l
  let q := z.1 / z.2
  decide (0 < z.2) && decide (z.2 ≤ z.1) && decide (t ≤ q) && z.1 % z.2 == 0 &&
    l.all (fun i => (q%i)*r i%i == 1) && !(seen.contains q) && testP c q

def label (D : ℕ) (r : Demand) (l : List ℕ) :=
  let z := parts D r l
  z.1 / z.2

def without (l b : List ℕ) := l.filter (fun i => !(b.contains i))
def blockOf (l : List ℕ) (q : ℕ) := Star.block l.toFinset q

def starPaths (c : Array Bool) (t D : ℕ) (r : Demand) :
    ℕ → List ℕ → List ℕ → Paths
  | 0,l,_ => if l.isEmpty then [∅] else []
  | _+1,[],_ => [∅]
  | _+1,[_],_ => []
  | k+1,i::j::xs,seen =>
    (j::xs).sublists.flatMap fun ys =>
      let b := i::ys
      if gate c t D r seen b then
        let q := label D r b
        (starPaths c t D r k (without (i::j::xs) b) (q::seen)).map (blockOf b q ∪ ·)
      else []

def stars (c : Array Bool) (t : ℕ) (r : Demand) (l : List ℕ) : Paths :=
  starPaths c t l.prod r l.length l.reverse []

/-- ps has no zero entries. r is queried on primes below the frontier only. -/
structure Active where
  ds : List ℕ
  count : ℕ
  debt : ℤ
  ps : List ℕ
  r : Demand

def enter (c : Array Bool) (t : ℕ) (s : Node) : Active :=
  ⟨s.ds,s.count,s.debt,activeList c t s,fun p => if p < t then s.atP p else 0⟩

def Active.room (a : Active) := 48 - a.count - a.ps.length
def Active.bound (a : Active) :=
  if 0 < a.debt then
    (((a.room * (U/2) + (a.ps.map upper).sum : ℕ) : ℤ) / a.debt).toNat
  else 48 * (1 - recipSum a.ds.toFinset).den

def Active.pool (a : Active) (c : Array Bool) (q : ℕ) :=
  if a.room < 2 then a.ps else a.ps ++ without (upTo c q) a.ps

def frugal (q : ℕ) (r : Demand) : List ℕ → ℕ → List (List ℕ)
  | [],_ => [[]]
  | p::xs,h =>
    if r p = 0 ∧ h < 2 then [[]] else
    let k := spend p q (r p)
    if k ≤ h then frugal q r xs h ++ (frugal q r xs (h-k)).map (p::·)
    else frugal q r xs h

def update (r : Demand) (q : ℕ) (B : List ℕ) (p : ℕ) : ℕ :=
  if p = q then (q - ((B.map (fun i => inv q i)).sum % q)) % q
  else if p ∈ B then after p (inv p q) (r p) else r p

def evolve (a : Active) (q : ℕ) (B : List ℕ) : Active :=
  let u := update a.r q B
  let ds := B.map (· * q)
  ⟨ds ++ a.ds,a.count + B.length,a.debt - (ds.map upper).sum,
    ((a.ps ++ without B a.ps) ++ [q]).filter (fun i => u i != 0), u⟩

def candidates (a : Active) (c : Array Bool) (q : ℕ) : List (List ℕ) :=
  (frugal q a.r (a.pool c q) a.room).filter (fun b => !b.isEmpty)

def direct (c : Array Bool) : ℕ → ℕ → Active → Paths
  | 0,_,_ => []
  | k+1,t,a =>
    if 48 < a.count + a.ps.length ∨ a.debt < -48 then [] else
    if a.ps.isEmpty then (if a.debt ≤ 0 then [∅] else []) else
    if a.count + a.ps.length = 48 then stars c t a.r a.ps else
    (between c t a.bound).flatMap fun q =>
      (candidates a c q).flatMap fun b =>
        (direct c k (q+1) (evolve a q b)).map (blockOf b q ∪ ·)

def driver (c : Array Bool) : DirectFn := fun t s _ => direct c 49 t (enter c t s)
def solve (t : ℕ) := engine t (driver (primeCache 1000001))

end Audit.Exec
