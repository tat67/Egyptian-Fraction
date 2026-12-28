import Audit.Jobs
namespace Audit.Exec

abbrev Fragment := List Batch × Worker
def leaf (f : Next) (u : Fragment) := work f u.1 u.2

/-- Continue splitting a row with no chosen edges, including the empty prefix. -/
def spread : List Batch → Worker → List Fragment
  | [],j => [([],j)]
  | b::bs,j =>
    if j.1.count == 0 then
      (produce [b] j.1 j.2).flatMap (spread bs)
    else [(b::bs,j)]

def frontier (t : ℕ) := spread (coreBatches t (desc t)) (seed t,0)
def cachedLeaf (t : ℕ) (bs : List Batch) : Fragment → Paths :=
  leaf (connect 503 t (runTail (driver (primeCache 1000001)) 503 bs))

end Audit.Exec
