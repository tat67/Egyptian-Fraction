#!/bin/bash
# Wrapper that runs the solver in cross-check mode (incr=3: every cached block evaluation is compared
# with the full level DP, the cost of every returned set is recomputed and the per-element multiplier
# sums are verified).  Use it in place of the solver binary in the test scripts, e.g.
#   python3 tests/differential.py tests/ef_crosscheck.sh 2 62 6
exec "$(dirname "$0")/../ef" "$@" incr=3
