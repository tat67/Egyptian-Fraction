import Audit.Jobs

open Audit Audit.Exec
def main (args : List String) : IO UInt32 := do
  let t := (args[0]?.bind String.toNat?).getD 83
  let d := (args[1]?.bind String.toNat?).getD 7
  if t != 83 && t != 79 then
    IO.eprintln "expected 83 or 79"
    return 2
  let t0 ← IO.monoMsNow
  let input := pending t d
  IO.eprintln s!"threshold {t} split {d} prefix survivors {input.1.length}"
  let rest := afterCore t
  let t1 ← IO.monoMsNow
  let raw := fork input.1 (work rest input.2)
  let t2 ← IO.monoMsNow
  IO.eprintln s!"raw rows {raw.length} setup {t1-t0} ms scan {t2-t1} ms"
  let rows := normalize raw
  for row in rows do
    IO.println (String.intercalate " " (row.map toString))
  return 0
