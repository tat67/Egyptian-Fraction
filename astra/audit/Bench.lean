import Audit.Core
open Audit Audit.Exec

def main (args : List String) : IO UInt32 := do
  let t := (args[0]?.bind String.toNat?).getD 83
  let n := (args[1]?.bind String.toNat?).getD 6
  if t != 79 && t != 83 then return 2
  let t0 ← IO.monoMsNow
  let jobs := coreBatches t (desc t)
  let prepared := jobs.take n
  IO.println s!"core {t} rows {prepared.length}"
  let t1 ← IO.monoMsNow
  let leaves := runCore (fun _ _ => [∅]) prepared (seed t) 0
  IO.println s!"core survivors {leaves.length}"
  let t2 ← IO.monoMsNow
  IO.println s!"setup {t1 - t0} ms, scan {t2 - t1} ms"
  return 0
