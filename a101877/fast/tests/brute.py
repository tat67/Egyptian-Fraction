#!/usr/bin/env python3
"""Independent brute force for small instances: is there S subset of [1..K] (optionally with K in S)
with sum 1/s == a/b ?  Exact integers over L = lcm(1..K), meet in the middle.  No pruning rules.
usage: brute.py a b K mode   (mode: prove | witness)   prints YES or NO"""
import sys, math
def decide(a, b, K, need):
    L = 1
    for i in range(1, K + 1): L = L * i // math.gcd(L, i)
    if (a * L) % b: return False
    T = a * L // b
    items = [L // i for i in range(1, K + 1)]
    if need:
        T -= items[-1]; items = items[:-1]
        if T < 0: return False
    h = len(items) // 2
    def sums(v):
        s = {0}
        for x in v:
            s |= {y + x for y in s if y + x <= T}
        return s
    A = sums(items[:h]); Bs = sums(items[h:])
    return any((T - y) in Bs for y in A)
if __name__ == "__main__":
    a, b, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); need = sys.argv[4] == "witness"
    print("YES" if decide(a, b, K, need) else "NO")
