#!/bin/bash
# Mutation test of the root-list enumerator (NOTES 2.10): each mutant has one deliberately wrong pruning rule in the
# enumeration of V; the gate "ROOTCHECK" (root list = plain enumeration of all n, tested by rootTest) must reject it.
# usage: tests/mutate_root.sh [NPRIMES]      (run from antichain/; default NPRIMES = 4)
NPR=${1:-4}
TMP=$(mktemp -d)
mut() {   # name, python replacement (old -> new)
  python3 - "$TMP/m.cpp" "$2" "$3" <<'PY'
import sys
s = open('padic_search.cpp').read(); old, new = sys.argv[2], sys.argv[3]
assert s.count(old) == 1, (s.count(old), old)
open(sys.argv[1], 'w').write(s.replace(old, new))
PY
  [ $? -eq 0 ] || { echo "mutant $1: PATCH FAILED"; return; }
  g++ -O2 -march=native -pthread -o $TMP/m $TMP/m.cpp 2>/dev/null || { echo "mutant $1: COMPILE FAILED"; return; }
  out=$(ROOTCHECK=1 $TMP/m 1140 43 1 --rootlist --nprimes $NPR --threads 4 --quiet 2>&1 | grep -E "ROOTCHECK" | head -1)
  case "$out" in *FAILED*) echo "mutant $1: rejected  ($out)";; *) echo "mutant $1: NOT DETECTED  ($out)";; esac
}
mut "per-node limit too small" 't.lim[k + 1] = k < 3 ? rootBS + ceilInv(max(t.asat[k + 1], (u64)L + 1)) : t.lim[k];' 't.lim[k + 1] = k < 3 ? rootBS - (rootBS >> 3) + ceilInv(max(t.asat[k + 1], (u64)L + 1)) : t.lim[k];'
mut "skipped primes overcharged" 'if (outC[j] >= LINF) break; skipped += outC[j]; if (base + skipped + sufMin[j] > lim) break;' 'if (outC[j] >= LINF) break; skipped += outC[j] + (outC[j] >> 2); if (base + skipped + sufMin[j] > lim) break;'
mut "wrong bucket (pairs)" 'if (d1 > rem) break; u32 b1 = g1.second + a1; if (b1 >= m1) b1 -= m1;
                for (auto& g2 : G[q2]) { i64 d2 = g2.first - mi2; if (d1 + d2 > rem) break; u32 b2 = g2.second + a2; if (b2 >= m2) b2 -= m2;
                    size_t key = (size_t)b1 * m2 + b2; t.look++; for' 'if (d1 > rem) break; u32 b1 = g1.second + a1 + 1; if (b1 >= m1) b1 -= m1;
                for (auto& g2 : G[q2]) { i64 d2 = g2.first - mi2; if (d1 + d2 > rem) break; u32 b2 = g2.second + a2; if (b2 >= m2) b2 -= m2;
                    size_t key = (size_t)b1 * m2 + b2; t.look++; for'
mut "sign of the residue" 'u32 ix = invmod(x, p); u32 f = (p - ix) % p;' 'u32 ix = invmod(x, p); u32 f = ix % p;'
mut "third prime budget halved" 'if (c12 + c3 > slack3) continue;' 'if (c12 + c3 > slack3 / 2) continue;'
mut "in-cost lower bound inflated" 't.minInSum[k + 1] = t.minInSum[k] + minIn[j];' 't.minInSum[k + 1] = t.minInSum[k] + minIn[j] + (minIn[j] >> 1);'
# (a mutant that doubles sufMin was tried as well; it is an equivalent mutant at L = 1140: the K = 42 root enumeration
#  gave the identical tree, 7,284,183,687 nodes and 1,190 candidates -- the suffix term never decides a cut there)
mut "B side lower bound doubled" 'c.lb += outC[j]; if (c.lb > bmax) continue;' 'c.lb += 2 * outC[j] + 30; if (c.lb > bmax) continue;'
rm -rf $TMP
