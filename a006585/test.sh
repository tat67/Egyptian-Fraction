#!/bin/bash
# Quick verification for n <= 7 (the n = 8 runs are listed in README.md).
set -e
cd "$(dirname "$0")"
known=(0 1 0 1 6 72 2320 245765)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0
check() {   # description, expected, actual
    if [ "$2" == "$3" ]; then echo "ok    $1: $3"; else echo "FAIL  $1: got $3, expected $2"; fail=1; fi
}
count() { "$@" 2>/dev/null | sed -n 's/.* count=\([0-9]*\).*/\1/p'; }

for n in 1 2 3 4 5 6; do
    b=$(python3 brute.py $n | sed -n 's/.*count=\([0-9]*\).*/\1/p')
    check "n=$n brute force (brute.py) vs OEIS" ${known[$n]} "$b"
    check "n=$n fast program" ${known[$n]} "$(count ./a006585 $n)"
    # the two programs must produce the same set of solutions, and every solution must check out
    ./a006585 $n --dump $tmp/fast$n.txt >/dev/null 2>&1
    python3 brute.py $n --print 2>/dev/null | sort > $tmp/brute$n.sorted
    sort $tmp/fast$n.txt > $tmp/fast$n.sorted
    if cmp -s $tmp/brute$n.sorted $tmp/fast$n.sorted; then echo "ok    n=$n solution lists identical"; else echo "FAIL  n=$n solution lists differ"; fail=1; fi
    check "n=$n solution list verified term by term" "n=$n verified solutions=${known[$n]}" "$(python3 verify_dump.py $n $tmp/fast$n.txt)"
done
n=7
check "n=7 fast program" ${known[7]} "$(count ./a006585 7)"
check "n=7 one thread" ${known[7]} "$(count ./a006585 7 -t 1)"
check "n=7 divisor loops only (--old)" ${known[7]} "$(count ./a006585 7 --old)"
check "n=7 block sieve + 128-bit path" ${known[7]} "$(count ./a006585 7 --sieve --force128)"
check "n=7 jobs = prefixes of length 1" ${known[7]} "$(count ./a006585 7 --split 1)"
check "n=7 jobs of about 500 nodes" ${known[7]} "$(count ./a006585 7 --chunk 500)"
check "n=7 self-checking build" ${known[7]} "$(count ./a006585_check 7)"
check "n=7 self-checking build, sieve + 128-bit" ${known[7]} "$(count ./a006585_check 7 --sieve --force128)"
./a006585 7 --dump $tmp/fast7.txt >/dev/null 2>&1
check "n=7 solution list verified term by term" "n=7 verified solutions=${known[7]}" "$(python3 verify_dump.py 7 $tmp/fast7.txt)"
# stop and resume: three shards with separate checkpoints, then a merge
for i in 0 1 2; do ./a006585 7 --chunk 500 --shard $i/3 --ckpt $tmp/s$i.ckpt >/dev/null 2>&1; done
check "n=7 three shards merged" ${known[7]} "$(count ./a006585 7 --chunk 500 --ckpt $tmp/t.ckpt --merge $tmp/s0.ckpt --merge $tmp/s1.ckpt --merge $tmp/s2.ckpt)"
if [ $fail == 0 ]; then echo "all tests passed"; else echo "SOME TESTS FAILED"; exit 1; fi
