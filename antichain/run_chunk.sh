#!/bin/bash
# One foreground chunk of a checkpointed padic_search run (resumable; repeat until the RESULT line says complete=1).
# usage: ./run_chunk.sh NAME SECONDS engine-args...
#   appends the engine output to runs/NAME.log, keeps the checkpoint in runs/NAME.done / runs/NAME.sol
#   (root-list phase: runs/NAME.root), and appends one status line to runs/progress.log
NAME=$1; SEC=$2; shift 2
mkdir -p runs
echo "=== $(date -u +%FT%TZ) chunk: ./padic_search $* --quiet --ckpt runs/$NAME --time $SEC" >> runs/$NAME.log
./padic_search "$@" --quiet --ckpt runs/$NAME --time $SEC >> runs/$NAME.log 2>&1
R=$(grep '^RESULT' runs/$NAME.log | tail -1)
RL=$(grep '^root list: tasks done' runs/$NAME.log | tail -1 | cut -d, -f1)
SOLS=0; [ -f runs/$NAME.sol ] && SOLS=$(sort -u runs/$NAME.sol | grep -c .)
echo "$(date -u +%FT%TZ) case=$NAME args='$*' ${RL:+[$RL] }solutions_so_far=$SOLS $R" >> runs/progress.log
echo "${RL:+[$RL] }solutions_so_far=$SOLS $R"
