Comparison of semiprime reciprocal-sum solutions

Published reference: arXiv:2612.20843v2, section 11.
GitHub snapshot: e7d2e000c493431a11809c5bae9f94bcc5c0a3b1
https://github.com/tat67/Egyptian-Fraction/tree/e7d2e000c493431a11809c5bae9f94bcc5c0a3b1
old47.txt = solutions47.txt (Git blob SHA-1 0dd116d88c07d005f42f0c4f9a1df27452e20300)
old48.txt = solutions48.txt (Git blob SHA-1 f438988859bb4e89332838abb0c7976dde97b039)

New calculation: independent rerun of the original solve_gpt.cpp. Run the reproduction commands in a copy to preserve the archived logs.

Reproduce from the files in this archive:
  g++ -std=c++20 -O3 -march=native solve_gpt.cpp -o solve
  ./solve > astra_subsets.txt 2> astra_run.log
  python3 compare.py

The Python script checks every solution individually using exact rational arithmetic and independent trial division, rejects duplicates, sorts each denominator list, and compares the sets of tuples without depending on their order. Hashes use ASCII decimal integers separated by single spaces, one solution per line with a trailing newline, sorted first by cardinality then lexicographically by tuple (numerical order).
This checks equality of the output collections; it is not a formal proof of the completeness of the new algorithm and does not constitute Lean verification.
