# Paper: integral reciprocal sums of distinct squarefree semiprimes

This directory contains the manuscript *"Integral sums of reciprocals of distinct squarefree semiprimes: The minimum of 47 terms and all representations of 1 with 47 or 48 terms"*. It also contains the scripts and logs of the verification work done for it.

The paper presents the results of this repository:

* **Theorem A** ([`../README.md`](../README.md)): a nonempty set of distinct squarefree semiprimes with an integral reciprocal sum has at least 47 elements, and 47 is attained. This is the main result.
* **Theorem B** ([`../README47.md`](../README47.md)): there are exactly 23 sets of 47 squarefree semiprimes whose reciprocal sum is 1.
* **Theorem C** ([`../README48.md`](../README48.md)): with the same method, there are exactly 620 sets of 48 squarefree semiprimes whose reciprocal sum is 1. They are listed in [`../solutions48.txt`](../solutions48.txt).

The computation uses the new core search of `semiprime48.cpp`, with the loss bound (P4), for all three budgets. The earlier programs `semiprime_reciprocals.cpp` and `semiprime47.cpp` gave identical results for Theorems A and B.

All three theorems are **computer-assisted**.

* **Step 1 (the core search)** is written as a Lean function, and Lean proves that it is exhaustive (`core_mem_search`).
* **Step 2 (the completions)** is not verified in Lean. The Lean formalization proves Theorems A and B *conditionally* on the explicit hypotheses `Search46'` and `Search47'`, which state the outcome of Step 2 for the cores output by the verified search.
* For Theorem C, Step 2 is not stated in Lean at all.

See [`AUDIT_REPORT.md`](AUDIT_REPORT.md) for the precise status of every ingredient.

The previous version of the paper, based on the earlier programs and without the verified search, is preserved as `paper_oldmethod.pdf`.

## Files

| file | purpose |
|---|---|
| `main.tex` | standalone manuscript including the bibliography, layout and tables |
| `paper.sty` | layout for the earlier modular version |
| `references.bib` | bibliography; the verification status of each entry is recorded in comments |
| `paper.pdf` | compiled manuscript (current version) |
| `paper_oldmethod.pdf` | the previous version of the manuscript (earlier programs, before the loss bound, the verified search and Theorem C) |
| `tables/*.tex` | historical table inputs, now embedded in main.tex |
| `verification/verify_paper_facts.py` | independent exact re-verification of all numbers in the paper and of the 23 solutions; generates `tables/hk_exact.tex`, `bigprime_table.tex`, `solutions_table.tex`, `full_solutions.tex` |
| `verification/facts.json`, `facts_output.txt` | output of the script above |
| `verification/analyze47.py` | instrumented re-run of the Python Step-2 cross-check (`../complete47.py`, same logic plus counters) |
| `verification/analyze47_budget47_output.txt` | its output on `../cores47.txt.gz` |
| `verification/rerun/` | re-execution of the budget-46 proof program, and the budget-46 core dump with its Python Step-2 check |
| `verification/rerun47/` | re-execution of the budget-47 search, with its core dump and a comparison against the recorded run (identical) |
| `verification/step1_bruteforce/` | brute-force validation of the Step-1 core enumeration on reduced instances (`run_bruteforce.sh`) |
| `verification/make_tables.py` | generates `tables/bruteforce_table.tex` and `tables/rerun_text.tex` from the logs |
| `verification/lean_axioms_output.txt` | output of `lake env lean AxiomsCheck.lean` |
| `verification/verify48_facts.py`, `verify48_facts_output.txt` | exact re-verification of the 620 sets of Theorem C and of every number about them in the paper (Theorem C, Table 5, Section 8) |
| `AUDIT_REPORT.md` | audit of the evidence behind the paper |

## Building the PDF

Run the following from the repository root with TeX Live and pdfLaTeX installed. The script test-compiles the standalone source and creates both `paper/main.pdf` and `paper/arxiv/arxiv_source.tar.gz`. The checked-in PDF is `paper/paper.pdf`.

```bash
bash paper/make_arxiv.sh
```

See [the supplement](supplement/README.md) and [the full rerun](../fullcheck/README.md) for the additional checks. The commands below refer to the original verification scripts.

## Re-running the verification

```
cd paper/verification
python3 verify_paper_facts.py                     # ~5 s; exact checks and table generation
gunzip -c ../../cores47.txt.gz > /tmp/cores47.txt
python3 analyze47.py /tmp/cores47.txt 47 11       # ~30 s; Step-2 recount for budget 47
bash step1_bruteforce/run_bruteforce.sh           # ~2 min; Step-1 brute-force validation
python3 make_tables.py                             # regenerate the log-derived tables
python3 verify48_facts.py ../../solutions48.txt   # < 1 s; the 620 sets of Theorem C
```

The runs of `semiprime48.cpp` behind Table 3 take 2 s, 65 s and 30 min on 4 cores (`../README48.md`, section "Running"). The comparison of the compiled Lean search with the C++ search is in `../validation48/lean_vs_cpp.sh`; see `../validation48/lean_runner/README.md`.

The budget-46 re-execution takes about 20–25 minutes on 4 cores, and the budget-47 re-execution about 5.4 hours. The reproduction commands are listed in `verification/rerun/README.md` and `verification/rerun47/README.md`.

## Pre-submission state (arXiv)

Replace John Doe in `main.tex` before submission. The paper cites the original computational snapshot at commit `e7d2e000`. See the [submission guide](../ARXIV_SUBMISSION.md) and [abstract](abstract.txt).
