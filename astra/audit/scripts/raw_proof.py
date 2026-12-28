"""Encode each exact compiled output as literal rows, not just signatures.
The record order is a hint only. Lean checks the permutation and each row.
Usage: python3 scripts/raw_proof.py 79|83 [--verify]
"""
from pathlib import Path
import hashlib,json,sys,math
base=Path(__file__).resolve().parents[1]
t=int(sys.argv[1])
assert t in (79,83) and sys.argv[2:] in ([],['--verify'])
src='expanded79' if t==79 else 'prefix83'
raw=(base/'logs'/(src+'-raw.txt')).read_bytes()
rows=[list(map(int,line.split())) for line in raw.splitlines()]
assert raw==''.join(' '.join(map(str,row))+'\n' for row in rows).encode()
w=json.loads((base/'data/witnesses.json').read_text())
order=sorted(w['rows'],key=lambda v:sum(d*d for d in v[1]))
index={tuple(row):i for i,(d,row) in enumerate(order)}
inds=[index[tuple(row)] for row in rows]
assert sorted(inds)==list(range(len(order)))
ds=[math.lcm(*row) for row in rows]
chunks=[rows[i:i+24] for i in range(0,len(rows),24)]
parts='\n\n'.join(f'def part{t}_{i} : List (List ℕ) :=\n  ['+',\n   '.join(str(row) for row in chunk)+']' for i,chunk in enumerate(chunks))
parts_sum=' ++ '.join(f'part{t}_{i}' for i,chunk in enumerate(chunks))
labels=', '.join(f'c{i}' for i in inds)
source=f"""import Audit.Output
import Audit.Bitmap

-- Exact integer literals from logs/{src}-raw.txt
-- SHA-256 {hashlib.sha256(raw).hexdigest()}
namespace Audit.Output
open Data

set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

{parts}

def rows{t} : List (List ℕ) :=
  {parts_sum}

def ids{t} : List ℕ := {inds}

def certs{t} : List Cert :=
  [{labels}]

def common{t} : List ℕ :=
  {ds}

theorem ids_ok{t} : ids{t}.Perm (List.range 643) := by
  exact Bitmap.range_perm (by decide +kernel)

-- A two-level table, so no access needs to traverse the entire data set.
private def fetch{t} (i : ℕ) : Cert :=
  let parts := [recs00,recs01,recs02,recs03,recs04,recs05,recs06,recs07,recs08,recs09,recs10]
  ((parts.getD (i / 60) []).getD (i % 60) c0)

theorem order{t} : certs{t}.Perm records := by
  have hs := ids_ok{t}.map fetch{t}
  have h1 : ids{t}.map fetch{t} = certs{t} := by rfl
  have h2 : (List.range 643).map fetch{t} = records := by rfl
  rwa [h1,h2] at hs

theorem terms{t} : rows{t} = certs{t}.map Cert.terms := by rfl

theorem widths{t} : testRows common{t} rows{t} = true := by decide +kernel

theorem raw{t} : Verified rows{t} :=
  verified order{t} terms{t} widths{t}

end Audit.Output
"""
out=base/'Audit'/f'Raw{t}.lean'
if sys.argv[2:]:assert out.read_bytes()==source.encode()
elif out.exists():assert out.read_bytes()==source.encode()
else:
    with out.open('xb') as f:f.write(source.encode())
print('checked',out.name,'rows',len(rows),'terms',sum(map(len,rows)),'maxD',max(ds),'sha256',hashlib.sha256(raw).hexdigest())
