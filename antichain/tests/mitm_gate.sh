#!/bin/bash
# Gate for the meet-in-the-middle fixer solver of plain_search (MITM=1) and for the hybrid mode (HYBRID=w): on every listed
# family (or slice of a family) the set of solutions must be identical to that of the standard solver, and no core of the
# standard run may hit the work cap.
#   tests/mitm_gate.sh                       standard solver  vs  MITM=1
#   ALT="HYBRID=2000" tests/mitm_gate.sh     standard solver  vs  hybrid with a tiny first-attempt cap (many fall-backs)
# (from antichain/; needs ./plain_search; about 9 minutes each on 4 cores)
ALT=${ALT:-MITM=1}
cd "$(dirname "$0")/.."
T=$(mktemp -d); fail=0
run(){ # run SLICE B K J W
  local sl=$1; shift
  SLICE=$sl ./plain_search "$@" 4 2>$T/a.err | sort > $T/a.out || { echo "FAIL (standard run) $*"; fail=1; return; }
  env $ALT SLICE=$sl ./plain_search "$@" 4 2>$T/b.err | sort > $T/b.out || { echo "FAIL ($ALT run) $*"; fail=1; return; }
  python3 tests/sol_to_sets.py $T/a.out > $T/a.sets; python3 tests/sol_to_sets.py $T/b.out > $T/b.sets
  local capped=$(tail -1 $T/a.err | sed 's/.*capped=//')
  if cmp -s $T/a.sets $T/b.sets && [ "$capped" = 0 ] && tail -1 $T/a.err | grep -q '^done' && tail -1 $T/b.err | grep -q '^done'; then
    echo "ok   plain_search $* SLICE=$sl : $(wc -l < $T/a.sets) solutions, identical ($(tail -1 $T/a.err)) $(grep -m1 ^hybrid $T/b.err)"
  else echo "FAIL plain_search $* SLICE=$sl : standard $(wc -l < $T/a.sets), $ALT $(wc -l < $T/b.sets), capped=$capped"; fail=1; fi
}
run 0/1  47 44 5 400      # J = 5, the 60-set gate
run 0/80 47 45 5 300      # J = 5, many solutions
run 0/8  61 43 4 600      # J = 4
run 1/8  61 43 4 600
run 0/1  43 44 4 300      # J = 4, small
run 0/60 43 44 3 300      # J = 3
rm -rf $T
[ $fail = 0 ] && echo "GATE PASSED ($ALT)" || { echo "GATE FAILED ($ALT)"; exit 1; }
