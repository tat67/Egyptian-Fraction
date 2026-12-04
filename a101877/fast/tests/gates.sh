#!/bin/bash
# Gate 1: reproduce a(1)..a(9): for every n, "prove n a(n)-1" must answer NONE (no subset of {1..a(n)-1}
# sums to n) and "witness n a(n)" must answer FOUND with a witness that passes the independent verifier.
# usage: tests/gates.sh <ef binary> <output dir> [threads]
EF=$1; OUT=$2; T=${3:-4}; mkdir -p "$OUT"; HERE=$(cd "$(dirname "$0")/.." && pwd)
A=(0 1 6 24 65 184 469 1243 3228 8498); ok=1
for n in 1 2 3 4 5 6 7 8 9; do
  a=${A[$n]}
  if [ $n -gt 1 ]; then
    r=$($EF prove $n $((a-1)) quiet=1 threads=$T | cut -c1-200); echo "$r"
    case "$r" in *NONE*) ;; *) ok=0; echo "GATE FAILURE: prove $n $((a-1))";; esac
  fi
  r=$($EF witness $n $a quiet=1 threads=$T)
  case "$r" in *FOUND*) echo "$r" | sed 's/.*S=//' | tr ',' '\n' > "$OUT/witness_a$n.txt"; echo "$r" | cut -c1-100
       python3 "$HERE/verify_witness_fractions.py" $n $a "$OUT/witness_a$n.txt" || ok=0;;
     *) ok=0; echo "GATE FAILURE: witness $n $a: $r" | cut -c1-200;; esac
done
[ $ok = 1 ] && echo "GATE 1 PASSED: a(1..9) = 1 6 24 65 184 469 1243 3228 8498 reproduced (a(n)-1 infeasible, witness at a(n) verified)" || echo "GATE 1 FAILED"
