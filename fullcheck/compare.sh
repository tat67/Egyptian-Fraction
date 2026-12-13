#!/bin/bash
set -euo pipefail
export LC_ALL=C
k=$1
python3 normalize.py arch$k.gz | sort --parallel=1 -S 420M > archive$k.sorted
python3 normalize.py fresh$k.txt | sort --parallel=1 -S 420M > fresh$k.sorted
cmp archive$k.sorted fresh$k.sorted
test -z "$(uniq -d fresh$k.sorted |head -1)"
wc -l *$k.sorted
sha256sum *$k.sorted
