import Audit.Prepared

open Audit Audit.Exec

/-- Reuse tables across slices, evaluating exactly the same pure worker as parallel. -/
def main (args : List String) : IO UInt32 := do
  let t := (args[0]?.bind String.toNat?).getD 83
  if t != 83 && t != 79 then return 2
  let input := pending t 1
  let jobs := input.1
  let total := jobs.length
  let pre := table t
  let f := work (reuse t pre) input.2
  IO.eprintln s!"ready table {t} batches {pre.length}"
  let sin ← IO.getStdin
  let sout ← IO.getStdout
  sout.putStrLn s!"READY {t} {total}"
  sout.flush
  repeat
    let line ← sin.getLine
    if line.isEmpty then break
    let fields := line.trimAscii.toString.splitOn " "
    let some offset := fields[0]?.bind String.toNat? | return 3
    let some width := fields[1]?.bind String.toNat? | return 4
    if width == 0 || offset + width > total then return 5
    let t₁ ← IO.monoMsNow
    let raw := ((jobs.drop offset).take width).flatMap f
    let t₂ ← IO.monoMsNow
    for row in raw do
      sout.putStrLn (String.intercalate " " ((row.sort (· ≤ ·)).map toString))
    sout.putStrLn s!"DONE {offset} {width} {raw.length} {t₂-t₁}"
    sout.flush
  return 0

