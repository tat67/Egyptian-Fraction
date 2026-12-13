#!/usr/bin/env bash
# Run in the extracted directory. Count and compare actual sets, not just totals.
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
sha256sum -c inputs.sha256
g++ -std=c++17 -O3 -march=native -pthread fast.cpp -o search
g++ -std=c++17 -O3 -Wall -fsanitize=undefined -fno-sanitize-recover=all shapes.cpp -o shapes -lgmpxx -lgmp
for k in 47 48;do
  ./search 2 --budget "$k" --dump "fresh$k.txt" > "run$k.log"
  python3 verify.py "$k" |tee "verification$k.log"
  bash compare.sh "$k" |tee "compare$k.log"
done
gzip -dc arch48.gz >archived48.txt
./shapes 47 <fresh47.txt >d47 2>shapes47.log
./shapes 48 <archived48.txt >d48 2>shapes48.log
python3 restore.py 47 fresh47.txt >restore47.log
python3 restore.py 48 archived48.txt >restore48.log
python3 two_check.py >two.log
cmp two48.txt two_checked.txt
python3 normalize.py two_checked.txt|sort >twoc
python3 normalize.py cores48_two_bb.txt|sort >twoa
cmp twoc twoa
for k in 47 48;do
  cmp "answers$k.txt" "alternate$k.txt"
  cat "shapes$k.log" "restore$k.log"
done
cat two.log
echo 'All comparisons passed.'
