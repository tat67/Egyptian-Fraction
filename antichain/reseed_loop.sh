#!/bin/bash
# reseed_loop.sh DIR MAXGEN [EMAX] -- iterate reseed.py (depth 0 and depth 1) until no new sets appear.
#   DIR/pool.sorted : every set known so far (LC_ALL=C sorted, one per line); updated after each generation
#   DIR/front.txt   : sets to reseed in the next generation (initially: the whole pool)
# Environment: DEPTHS (default "0 1"), RESEED_OPTS (extra options for reseed.py, e.g. "--tlast 10").
# Resumable: DIR/gen holds the last finished generation; DIR/loop.log one line per generation.
# Search only: the sets found are verified separately (verify_antichain.py / verify_antichain / verify_crt).
export LC_ALL=C
D=$1; MAXGEN=$2; EMAX=${3:-1000000}
cd "$(dirname "$0")"
pool=$D/pool.sorted; front=$D/front.txt
sort -u "$pool" -o "$pool"
gen=$(cat "$D/gen" 2>/dev/null || echo 0)
while [ -s "$front" ] && [ "$gen" -lt "$MAXGEN" ]; do
  g=$((gen + 1)); t0=$(date +%s)
  for depth in ${DEPTHS:-0 1}; do
    for w in 0 1 2 3; do
      python3 reseed.py "$front" --depth $depth --emax "$EMAX" --worker $w/4 --budget 1000000 --seedlimit 20 $RESEED_OPTS \
        --stats "$D/stats.log" > "$D/g$g.d$depth.w$w.out" 2>> "$D/err.log" &
    done
    wait
  done
  cat "$D"/g$g.d*.w*.out | sort -u | comm -23 - "$pool" > "$D/g$g.new"
  sort -u -m "$pool" "$D/g$g.new" -o "$pool.tmp" && mv "$pool.tmp" "$pool"
  cp "$D/g$g.new" "$front"
  echo "$g" > "$D/gen"; gen=$g
  echo "gen $g: $(wc -l < "$D/g$g.new") new, pool $(wc -l < "$pool"), $(( $(date +%s) - t0 )) s, $(date -u +%FT%TZ)" >> "$D/loop.log"
done
echo "done: gen $gen, frontier $(wc -l < "$front")" >> "$D/loop.log"
