#!/bin/bash
# One foreground chunk of a checkpointed padic_search run (resumable; repeat until the RESULT line says complete=1).
# usage: ./run_chunk.sh NAME SECONDS engine-args...
#   appends the engine output to runs/NAME.log, keeps the checkpoint in runs/NAME.done / runs/NAME.sol,
#   and appends one status line to runs/progress.log
NAME=$1; SEC=$2; shift 2
mkdir -p runs
echo "=== $(date -u +%FT%TZ) chunk: ./padic_search $* --quiet --ckpt runs/$NAME --time $SEC" >> runs/$NAME.log
./padic_search "$@" --quiet --ckpt runs/$NAME --time $SEC >> runs/$NAME.log 2>&1
R=$(grep '^RESULT' runs/$NAME.log | tail -1)
echo "$(date -u +%FT%TZ) case=$NAME args='$*' $R" >> runs/progress.log
echo "$R"
