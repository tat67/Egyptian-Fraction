import Audit.Fast
import Mathlib.Data.Finset.Sort

open Finset
namespace Audit.Exec

abbrev Worker := Node × ℕ
abbrev Queue := List Worker
abbrev QueueNext := Node → ℕ → Queue

def enqueue (finish : QueueNext) : List Move → Node → ℕ → ℤ → Queue
  | [],s,k,z => if alive false s k z then finish s k else []
  | x::xs,s,k,z =>
    if alive false s k z then
      let u := s.atP x.p
      let v := s.atP x.q
      let rest := x.rest u v z
      let no := enqueue finish xs s k (x.no u v rest)
      if s.count + k == 48 then no else
        let r := x.rp u
        let l := x.rq v
        let y := put s x.p x.q x.d x.value r l
        no ++ enqueue finish xs y k (x.yes r l rest)
    else []

def produce : List Batch → QueueNext
  | [] => fun s k => [(s,k)]
  | b::bs => fun s k =>
    if 48 < s.count + k || s.debt < -48 then []
    else match b.options with
      | [] => []
      | o::os =>
        let v := pick s os o (initial o s)
        enqueue (fun u m => produce bs u (m + flag (u.atP b.q))) v.1.data s k v.2

def restore (s : Node) (l : Paths) := l.map (s.ds.toFinset ∪ ·)
def work (finish : Next) (rest : List Batch) (job : Worker) :=
  restore job.1 (runCore finish rest job.1 job.2)

def fork (jobs : Queue) (f : Worker → Paths) : Paths :=
  (jobs.map (fun j => Task.spawn fun _ => f j)).flatMap Task.get

def afterCore (t : ℕ) : Next :=
  connect 503 t (runTail (driver (primeCache 1000001)) 503 (tailBatches (503-t) t))

def pending (t : ℕ) (d : ℕ) : Queue × List Batch :=
  let bs := coreBatches t (desc t)
  (produce (bs.take d) (seed t) 0,bs.drop d)

def parallel (t d : ℕ) : Paths :=
  let input := pending t d
  fork input.1 (work (afterCore t) input.2)

def before (a b : List ℕ) := decide (a.length < b.length ∨ (a.length = b.length ∧ a ≤ b))
def normalize (l : Paths) := (l.map fun s => s.sort (· ≤ ·)).mergeSort before

end Audit.Exec
