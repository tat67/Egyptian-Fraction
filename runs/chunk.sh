#!/bin/bash
# One checkpointed chunk of a Phase-2 search.  usage: runs/chunk.sh n N RUNID [tlimit] [extra solver args...]
# Appends the solver log to runs/n<n>/N<N>.log, writes the result line to runs/n<n>/N<N>.out and
# records wall/CPU time in runs/cpu_time.csv (via runs/timed.py).  Resumes from runs/n<n>/N<N>.ckpt.
set -u
n=$1; N=$2; id=$3; tl=${4:-500}; shift; shift; shift; shift || true
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root/a101877/fast" || exit 1
mkdir -p "$root/runs/n$n"
echo "# chunk $id start $(date -u +%Y-%m-%dT%H:%M:%SZ)" >> "$root/runs/n$n/N$N.log"
python3 "$root/runs/timed.py" "$id" phase=2 -- ./ef witness "$n" "$N" threads=4 tlimit="$tl" out="$root/runs/n$n/N$N" "$@" > "$root/runs/n$n/N$N.out" 2>> "$root/runs/n$n/N$N.log"
res=$(head -c 160 "$root/runs/n$n/N$N.out" | cut -d' ' -f1-12)
echo "$(date -u +%Y-%m-%dT%H:%M:%SZ) n=$n N=$N chunk=$id: $res" >> "$root/runs/chunks.log"
echo "$res"
