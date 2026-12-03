#!/bin/bash
# Gate suite for padic_search (run from the antichain/ directory).  Appends to runs/gates.log.
# usage: tests/run_gates.sh [quick]
LOG=runs/gates.log
say() { echo "$@" | tee -a $LOG; }
say "=== gates $(date -u +%FT%TZ)  binary: $(md5sum padic_search | cut -c1-12)  source: $(md5sum padic_search.cpp | cut -c1-12)"
say "[brute, full universe]  $(python3 tests/brute_gate.py 60 1001 | tail -1)"
say "[brute, semiprimes]     $(python3 tests/brute_gate.py 30 1002 --semi | tail -1)"
say "[48-term list]          $(python3 tests/gate48.py 4 | tr '\n' ';')"
say "[planted 42+0]          $(python3 tests/plant_gate.py 1140 42 0 4 11 --threads 4 | tail -1)"
say "[planted 41+1 shift 1/100] $(PLANT_SHIFT=1/100 python3 tests/plant_gate.py 1140 42 1 4 31 --threads 4 --budget 10 | tail -1)"
say "[brute, root list, L up to 120]  $(python3 tests/brute_gate.py 6 1003 --big | tail -1)"
say "[root list = brute force, K=43, n with <= 3 primes]  $(ROOTCHECK=1 ./padic_search 1140 43 1 --rootlist --nprimes 3 --threads 4 --quiet | grep -E 'ROOTCHECK|^RESULT' | tr '\n' ';')"
say "[root list = brute force, K=43, n with <= 4 primes]  $(ROOTCHECK=1 ./padic_search 1140 43 1 --rootlist --nprimes 4 --threads 4 --quiet | grep -E 'ROOTCHECK|^RESULT' | tr '\n' ';')"
say "[planted 41+1 shift 1/100, root list] $(PLANT_SHIFT=1/100 python3 tests/plant_gate.py 1140 42 1 4 31 --threads 4 --budget 10 --rootlist | tail -1)"
say "[planted 42+1 (K=43) shift 1/100, root list] $(PLANT_SHIFT=1/100 python3 tests/plant_gate.py 1140 43 1 3 71 --threads 4 --budget 10 --rootlist | tail -1)"
say "[mutation, root enumerator]  $(tests/mutate_root.sh 4 | grep -c rejected) of $(grep -c '^mut "' tests/mutate_root.sh) mutants rejected"
if [ "$1" != "quick" ]; then
say "[root list = brute force, K=43, n with <= 5 primes]  $(ROOTCHECK=1 ./padic_search 1140 43 1 --rootlist --nprimes 5 --threads 4 --quiet | grep -E 'ROOTCHECK|^RESULT' | tr '\n' ';')"
say "[planted 41+1 full slack, root list] $(python3 tests/plant_gate.py 1140 42 1 1 61 --threads 4 --budget 10 --rootlist | tail -1)"
say "[planted 41+1 shift 1/200] $(PLANT_SHIFT=1/200 python3 tests/plant_gate.py 1140 42 1 3 41 --threads 4 --budget 10 | tail -1)"
fi
say "=== end"
