#!/bin/bash
# One checkpointed run for n = 11.  usage: runs/chunk11.sh N RUNID [tlimit] [extra solver args...]
set -u
N=$1; id=$2; tl=${3:-420}; shift; shift; shift || true
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root/a101877/fast" || exit 1
mkdir -p "$root/runs/n11"
echo "# run $id start $(date -u +%Y-%m-%dT%H:%M:%SZ)" >> "$root/runs/n11/N$N.log"
python3 "$root/runs/timed.py" "$id" phase=2-n11 -- ./ef witness 11 "$N" threads=4 tlimit="$tl" out="$root/runs/n11/N$N" "$@" > "$root/runs/n11/N$N.out" 2>> "$root/runs/n11/N$N.log"
res=$(head -c 200 "$root/runs/n11/N$N.out" | cut -d' ' -f1-14)
echo "$(date -u +%Y-%m-%dT%H:%M:%SZ) n=11 N=$N run=$id: $res" >> "$root/runs/chunks.log"
echo "$res"
