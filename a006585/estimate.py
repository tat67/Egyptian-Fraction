#!/usr/bin/env python3
"""Feasibility estimate for a(N) from sampled sub-ranges.

usage: estimate.py LEVELS_OUTPUT SAMPLE_RESULTS [SAMPLE_RESULTS ...]

LEVELS_OUTPUT   output of  ./levels N --sample K LEN SEED  (histogram of the tree: for every
                bucket 2^i <= R < 2^(i+1) the number of prefixes with three terms left and the
                exact number of two-terms-left nodes below them)
SAMPLE_RESULTS  output of  ./a006585 N --samples FILE  ("R bucket nodes solutions cpu ..." lines)

For every bucket the cost per node is estimated by (sum of cpu) / (sum of nodes) over the sampled
windows and multiplied by the exact number of nodes of the bucket.  The error is estimated with a
bootstrap over the samples of each bucket (it covers the sampling error only, not differences
between machines).
"""
import random
import sys


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    nodes_in = {}
    for line in open(sys.argv[1]):
        t = line.split()
        if len(t) == 4 and t[0].isdigit() and t[1].isdigit():
            nodes_in[int(t[0])] = int(t[2])
    samples = {}
    for name in sys.argv[2:]:
        for line in open(name):
            t = line.split()
            if len(t) >= 5 and t[0] == "R":
                samples.setdefault(int(t[1]), []).append((int(t[2]), float(t[4]), int(t[3])))
    total_nodes = sum(nodes_in.values())
    print(f"two-terms-left nodes in the tree: {total_nodes}")
    print(f"{'bucket':>6} {'nodes in tree':>18} {'share%':>7} {'samples':>7} {'sampled nodes':>13} {'us/node':>8} {'CPU-years':>10}")
    year = 365.25 * 86400
    est = 0.0
    missing = 0
    for b in sorted(nodes_in):
        sm = samples.get(b, [])
        sn = sum(x[0] for x in sm)
        st = sum(x[1] for x in sm)
        if sn == 0:
            missing += nodes_in[b]
            continue
        rate = st / sn
        est += rate * nodes_in[b]
        print(f"{b:>6} {nodes_in[b]:>18} {100.0 * nodes_in[b] / total_nodes:>7.3f} {len(sm):>7} {sn:>13} {1e6 * rate:>8.3f} {rate * nodes_in[b] / year:>10.3f}")
    rng = random.Random(12345)
    boots = []
    for _ in range(2000):
        tot = 0.0
        for b, sm in samples.items():
            if b not in nodes_in:
                continue
            pick = [sm[rng.randrange(len(sm))] for _ in sm]
            sn = sum(x[0] for x in pick)
            if sn:
                tot += sum(x[1] for x in pick) / sn * nodes_in[b]
        boots.append(tot)
    boots.sort()
    lo, hi = boots[int(0.025 * len(boots))], boots[int(0.975 * len(boots))]
    print(f"nodes in buckets without samples: {missing}")
    print(f"estimated CPU time: {est:.4g} s = {est / year:.3f} CPU-years")
    print(f"bootstrap 95% interval: {lo:.4g} .. {hi:.4g} s = {lo / year:.3f} .. {hi / year:.3f} CPU-years")
    print(f"average cost: {1e6 * est / (total_nodes - missing):.3f} microseconds per two-terms-left node")


if __name__ == "__main__":
    main()
