#!/bin/bash
# Run several checkpointed chunks back to back.  usage: runs/loop.sh n N FIRSTIDX COUNT [tlimit] [extra solver args...]
# Run ids are n<n>_N<N>_run<idx> (3 digits).  Stops as soon as the result is FOUND or NONE.  After every chunk the
# model and checkpoint are archived (gzip) under runs/checkpoints/ so that they can be committed.
set -u
n=$1; N=$2; first=$3; count=$4; tl=${5:-535}; shift; shift; shift; shift; shift || true
root="$(cd "$(dirname "$0")/.." && pwd)"
tag=${TAG:-}
mkdir -p "$root/runs/checkpoints"
for ((i=first; i<first+count; ++i)); do
  id=$(printf "n%d_N%d_run%03d" "$n" "$N" "$i")
  if [ "$n" = 11 ]; then "$root/runs/chunk11.sh" "$N" "$id" "$tl" "$@"; else "$root/runs/chunk.sh" "$n" "$N" "$id" "$tl" "$@"; fi
  for ext in model ckpt; do
    f="$root/runs/n$n/N$N$tag.$ext"; [ -f "$f" ] && gzip -c "$f" > "$root/runs/checkpoints/n${n}_N$N$tag.$ext.gz.tmp" && mv "$root/runs/checkpoints/n${n}_N$N$tag.$ext.gz.tmp" "$root/runs/checkpoints/n${n}_N$N$tag.$ext.gz"
  done
  if grep -qE " (FOUND|NONE) " "$root/runs/n$n/N$N$tag.out" && ! grep -q "UNDECIDED" "$root/runs/n$n/N$N$tag.out"; then echo "DECIDED in chunk $id"; break; fi
done
