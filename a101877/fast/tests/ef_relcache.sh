#!/bin/bash
# Wrapper that runs the solver (binary $EF_BIN, default ../ef) with the relation cache enabled: one cache file per
# (mode, target, K) in $EF_RELCACHE_DIR.  Use it in place of the solver binary in the test scripts to test the
# relcache= code path, e.g.   EF_RELCACHE_DIR=/tmp/rc python3 tests/split_test.py tests/ef_relcache.sh 10 21 7
d="${EF_RELCACHE_DIR:?set EF_RELCACHE_DIR}"; mkdir -p "$d"
t=$(echo "$2" | tr '/' '_')
exec "${EF_BIN:-$(dirname "$0")/../ef}" "$@" relcache="$d/rel_$1_${t}_$3.bin"
