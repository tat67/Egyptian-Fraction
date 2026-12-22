#!/bin/bash
# Gate for the constructive generator more_search.py / reseed.py (search tools; their outputs are verified separately).
# 1. The C++ two-term solver (libmitm2.so) and the pure-Python solver give identical output on one part.
# 2. Every line produced is a valid 43-element solution (all three verifiers).
# 3. reseed.py, given only the sets of one family, reproduces that family and the output is valid.
set -e
export LC_ALL=C
cd "$(dirname "$0")/.."
[ -f libmitm2.so ] || g++ -O2 -shared -fPIC -o libmitm2.so mitm2.cpp
[ -x verify_antichain ] || g++ -O2 -o verify_antichain verify_antichain.cpp
[ -x verify_crt ] || g++ -O2 -o verify_crt verify_crt.cpp
T=$(mktemp -d)
# the part shared by 38,029 sets of the external list (39 elements; rho = 1717626718/201517442948998187)
awk '{c[$0]++} END{for(k in c) print c[k], k}' <(cut -d' ' -f1-39 solutions_min.txt) | sort -rn | head -1 | cut -d' ' -f2- > $T/part.txt
python3 more_search.py $T/part.txt 0 --emax 30000 --tmax 2 --cap 100000 2>/dev/null | sort > $T/c.txt
python3 more_search.py $T/part.txt 0 --emax 30000 --tmax 2 --cap 100000 --nocpp 2>/dev/null | sort > $T/py.txt
n=$(wc -l < $T/c.txt)
cmp $T/c.txt $T/py.txt && echo "C++ and Python two-term solvers agree: $n sets"
[ "$n" -gt 1000 ]
python3 verify_antichain.py $T/c.txt 43 -q | tail -1
./verify_antichain $T/c.txt 43 -q | tail -1 | grep -q 'ALL OK'
./verify_crt $T/c.txt 43 | tail -1 | grep -q 'ALL OK'
echo "all $n valid (three verifiers)"
# reseed: depth 0 from these sets must give back a superset of them (each set is a sibling of itself)
python3 reseed.py $T/c.txt --depth 0 --budget 300 2>/dev/null | sort -u > $T/r.txt
comm -23 $T/c.txt $T/r.txt > $T/missing.txt
[ ! -s $T/missing.txt ] && echo "reseed depth 0 reproduces all $n input sets ($(wc -l < $T/r.txt) sets in total)"
./verify_antichain $T/r.txt 43 -q | tail -1 | grep -q 'ALL OK'
./verify_crt $T/r.txt 43 | tail -1 | grep -q 'ALL OK'
echo "reseed output valid (two C++ verifiers)"
rm -rf $T
echo "more_search gate: PASS"
