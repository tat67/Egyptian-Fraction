import Audit.Fast

open Audit Audit.Exec
namespace Probe
def out {α : Type} [ToString α] (label : String) (xs : List α) : IO Unit :=
  IO.println (label ++ " " ++ String.intercalate " " (xs.map toString))

def emit (tag : String) (q : ℕ) (o : Offer) : IO Unit := do
  IO.println s!"{tag} {q} {o.rate}"
  for (p,y) in o.cells do out s!"H {p}" y.toList
  for m in o.data do
    IO.println s!"M {m.p} {m.q} {m.d} {m.value} {m.cost} {m.ip} {m.iq}"
    out "OP" m.oldP.toList
    out "OQ" m.oldQ.toList
    out "NP" m.nextP.toList
    out "NQ" m.nextQ.toList

def probe (t : ℕ) : IO Unit := do
  for p in upTo (primeCache 1000001) 1000001 do IO.println s!"P {p}"
  let ps := (desc 503).reverse
  for p in ps do
    out s!"I {p}" (ps.map (inv p))
    for a in rates do
      let mut y := base a p
      out s!"S {p} {a} 503" y.toList
      for q in desc 503 do
        if p < q then
          y := bump p (inv p q) (score a (p*q)) y
          out s!"S {p} {a} {q}" y.toList
  for p in (desc t).reverse do
    for q in (desc t).reverse do
      out s!"D {p} {q} {upper (p*q)}" ((List.range p).map (after p (inv p q)))
  for batch in coreBatches t (desc t) do
    let q := batch.q
    let vs := (desc (q+1)).reverse
    for o in batch.options do
      let a := o.rate
      let z := start t a 0
      let w := balance q a z
      for p in vs do
        out s!"W {q} {a} {p}" (vs.map (atW w p))
        let mut y := lookup z p
        let mut k := 0
        out s!"F {q} {a} {p} {k}" y.toList
        for j in vs do
          k := k + 1
          if j != p then
            y := bump p (inv p j) (atW w p j) y
          out s!"F {q} {a} {p} {k}" y.toList
      emit "CORE" q o
  for batch in tailBatches (503-t) t do
    for o in batch.options do emit "TAIL" batch.q o
end Probe

def main (args : List String) : IO UInt32 := do
  let t := (args[0]?.bind String.toNat?).getD 83
  if t != 83 && t != 79 then return 2
  Probe.probe t
  return 0
