# Archived checkpoints (gzip)

| files | what |
|---|---|
| `n10_N22794.{model,ckpt}.gz` | in-tree part of the infeasibility proof of N = 22794 (n = 10): root model and the checkpoint with the 42 open nodes that became the ledger `runs/n10/rr22794/` |
| `n10_N22795w.*`, `n10_N22796w.*`, `n10_N22797w.*` | undecided witness dives (configuration `nodom=1 nocanon=1`) at N = 22795, 22796, 22797 |
| `n11_N60600.*` | undecided witness dive at N = 60600 (n = 11) |

Usage: `gunzip -c X.model.gz > runs/n<n>/N<N>.model` (same for `.ckpt`), then `runs/chunk.sh` / `runs/loop.sh`
continue from there with the same solver options.  Checkpoints of the long n = 11 dives (60610, 60619, 60620,
60625: 3–30 MB each) and of dives that ended with a witness are not kept; no result rests on them.
