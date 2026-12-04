#!/bin/bash
# compact status of the running Phase-2 jobs
cd "$(dirname "$0")/.." || exit 1
date -u +%Y-%m-%dT%H:%M:%SZ
for d in runs/n10/rr* runs/n11/rr*; do
  [ -f "$d/state.json" ] || continue
  echo "$d: $(python3 runs/rr_driver.py status "$d" 2>/dev/null | head -n 1)"
  tail -n 1 "$d/driver.log" 2>/dev/null | cut -c1-210
done
