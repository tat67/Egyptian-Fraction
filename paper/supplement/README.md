# Additional computations for the revised paper

The paper compiles independently with latexmk -pdf main.tex. The following optional checks require Python 3.10 or later with assertions enabled, GCC, patch and Poppler. Run them in a fresh copy of the repository at https://github.com/tat67/Egyptian-Fraction/tree/e7d2e000c493431a11809c5bae9f94bcc5c0a3b1 with this supplement directory and the revised main.pdf copied into the repository root.

```bash
set -eu
pdftotext -layout main.pdf paper.txt
cp validation48/cores48_two_bb.txt .
g++ -O3 -march=native -pthread semiprime48.cpp -o original
patch -o fast.cpp semiprime48.cpp < supplement/speed.patch
g++ -O3 -march=native -pthread fast.cpp -o fast
for k in 46 47; do
  ./original 2 --budget "$k" --dump "c$k" > "o$k"
  ./fast 2 --budget "$k" --dump "f$k" > "fo$k"
done
python3 supplement/compare.py
python3 supplement/audit.py
python3 supplement/ordered_stars.py
python3 complete48.py cores48_two_bb.txt 48 2
```

The two Python checks use the same shape generator. They abort on unexpected completions. The extraction of Appendix A depends on the layout produced by pdftotext. The checks at budget 48 verify the supplied solutions and the supplied two-edge cores. They do not repeat the full budget-48 enumeration.

For the timing comparison in Section 11, run the two executables alternately three times each with arguments 2 --budget 46 and without --dump. The files sbench1 through sbench3 correspond to the original program, fbench1 through fbench3 to the modified program. The other timing logs include runs under concurrent load and are excluded from that comparison. The optional log.patch corrects the decimal display and returns a nonzero status on an incomplete run. It was not used for the benchmarks.
