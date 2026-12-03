#!/bin/bash
# One foreground chunk (slice) of a constructive search with plain_search (resumable; repeat until "all slices done").
# usage: ./run_plain.sh NAME NSLICES B K J W [threads]
#   slice i of NSLICES = the cores with index = i (mod NSLICES); finished slices are recorded in runs/NAME.slices,
#   solutions are appended to runs/NAME.sol, the program's status lines to runs/NAME.log, one line to runs/progress.log
NAME=$1; NS=$2; B=$3; K=$4; J=$5; W=$6; TH=${7:-4}
mkdir -p runs; touch runs/$NAME.slices runs/$NAME.sol
for ((i=0;i<NS;i++)); do
  grep -qx "$i" runs/$NAME.slices && continue
  T0=$(date +%s)
  echo "=== $(date -u +%FT%TZ) slice $i/$NS: SLICE=$i/$NS ./plain_search $B $K $J $W $TH" >> runs/$NAME.log
  SLICE=$i/$NS ./plain_search $B $K $J $W $TH > runs/$NAME.tmp 2>> runs/$NAME.err || { echo "slice $i FAILED"; exit 1; }
  grep '^SOLUTION' runs/$NAME.tmp >> runs/$NAME.sol; tail -1 runs/$NAME.err >> runs/$NAME.log; grep -m1 '^B=' runs/$NAME.err >> runs/$NAME.log; rm -f runs/$NAME.tmp runs/$NAME.err
  echo "$i" >> runs/$NAME.slices
  ND=$(grep -c . runs/$NAME.slices); NSOL=$(sort -u runs/$NAME.sol | grep -c .)
  echo "$(date -u +%FT%TZ) case=$NAME plain_search $B $K $J $W: slices done $ND/$NS, solutions so far $NSOL, last slice $(( $(date +%s) - T0 )) s" | tee -a runs/progress.log
  exit 0
done
echo "all slices done: $(sort -u runs/$NAME.sol | grep -c .) solutions"
