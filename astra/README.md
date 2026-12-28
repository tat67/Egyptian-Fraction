# Independent accelerated computation

This directory contains the accelerated search for finite sets of distinct products of two distinct primes, with reciprocal sum 1 and at most 48 terms. It accompanies the addendum to [arXiv:2612.20843v2](https://arxiv.org/abs/2612.20843v2). The original paper, code and formalization in [the reference snapshot](https://github.com/tat67/Egyptian-Fraction/tree/e7d2e000c493431a11809c5bae9f94bcc5c0a3b1) are unchanged. OpenAI GPT-6.3 Astra assisted with the method, code, Lean audit and addendum.

## Results and scope

| Number of terms | At most 46 | 47 | 48 | Total |
|---|---:|---:|---:|---:|
| Reference sets | 0 | 23 | 620 | 643 |
| C++ rerun | 0 | 23 | 620 | 643 |
| Compiled Lean, threshold 79 | 0 | 23 | 620 | 643 |
| Compiled Lean, threshold 83 | 0 | 23 | 620 | 643 |

The reference files are copies of the two solution files at the pinned commit. Both set differences are empty. Each compiled Lean run produced 643 distinct rows before deduplication. The canonical ASCII output has SHA-256 `b8fd8eeaa9b7ba16c7404aebc05b24393cd0cbc879428ba49d0244ec4816d24b`. The original C++ time of 70.865 s was reported separately. The saved rerun took 58.990 s. Conditions differed from the earlier 1770 s computation.

The search splits scores between endpoints, bounds each row by residue dynamic programming, and recovers star centres when the remaining demands exhaust the term budget. See the [audit report](audit/AUDIT_JA.md) for pruning, integer ranges, stopping conditions and implementation limits.

* [Search.lean](audit/Audit/Search.lean) and [Result.lean](audit/Audit/Result.lean) establish finiteness and duplicate-free exhaustiveness of the mathematical and executable Lean searches. The thresholds are parameters of the same Lean development.
* [Verdict.lean](audit/Audit/Verdict.lean) and the two Raw modules verify the explicit output literals. [The axiom log](audit/logs/axioms.log) covers 271 declarations. [Fresh kernel replay](audit/logs/star271-fresh.log) exited successfully.
* The closed equality `(Audit.Exec.parallel 83 1).length = 643` remains a computational result. The kernel-checked unconditional lower bound on the number of terms is 46. The numerical classification and the exclusion of exactly 46 terms still require the full computation. Selected C++ operations have Lean models. Full C++ semantics, compilation and I/O are outside the proof.

## Check the saved results

From this directory, on Linux with Python 3.11 or later and GNU coreutils, run the following without Python optimization. No search or network access is required.

```sh
sha256sum -c SHA256SUMS
(cd comparison && sha256sum -c SHA256SUMS.txt && python3 compare.py)
python3 audit/scripts/verify_all.py
```

The verifier checks the two raw orders and all 31,578 interval records. The 83 ledger combines a finer subdivision of the first eight jobs with the remaining original jobs. The partial suffix alone is not the full search. The comparison and audit carry byte-identical copies of the C++ source and shared inputs so each can be run independently. Git stores identical blobs once.

## Reproduce the computation

In a fresh checkout use GCC with C++20 and signed 128-bit integer support. Keep outputs outside the archived evidence.

```sh
out=$(mktemp -d)
g++ -std=c++20 -O3 -march=native comparison/solve_gpt.cpp -o "$out/solve"
for t in 83 79; do
  "$out/solve" "$t" > "$out/$t.txt" 2> "$out/$t.log" || exit 1
  cmp comparison/astra_subsets.txt "$out/$t.txt" || exit 1
done
```

Use Lean 4.35.0-rc3 via elan and the pinned mathlib dependencies in [audit/lake-manifest.json](audit/lake-manifest.json). The following commands need network access for dependency installation. The full replay takes substantial CPU and memory. Use a new destination for each run.

```sh
cd audit
python3 scripts/fetch_pinned.py
lake exe cache get $(cat cache-modules.txt)
python3 scripts/verify_all.py --build
lake env leanchecker-paranoid --fresh --verbose Audit
python3 scripts/replay.py smoke
python3 -u scripts/replay.py fresh ../fresh-replay 4
```

See [audit/README.md](audit/README.md) for resumption and interpretation. SciPy and NumPy are needed only for optional exploratory optimization. The proof uses checked integer certificates. Historical failed constant reductions in `logs/kernel-*.log` are excluded from the project. The public package omits private recovery records, superseded staging files, build caches and duplicate intermediate archives. Its manifests cover the published files.
