import Audit.Spread

namespace Audit.Exec

def prefixJobs (t : ℕ) : List Fragment :=
  let z := pending t 1
  (z.1.take 8).flatMap (spread z.2)

end Audit.Exec
