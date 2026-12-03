#!/usr/bin/env python3
"""Convert SOLUTION lines of plain_search (files given as arguments) into sorted sets, one per line (elements ascending),
lines sorted lexicographically as integer sequences, duplicates removed.  Optional first argument --size K keeps K-element sets."""
import sys
args = sys.argv[1:]; K = None
if args and args[0] == "--size": K = int(args[1]); args = args[2:]
sets = set()
for fn in args:
    for line in open(fn):
        if line.startswith("SOLUTION"):
            body = line.split(":", 1)[1].replace("|", " ")
            v = tuple(sorted(int(x) for x in body.split()))
        elif line.strip() and line.split()[0].isdigit():
            v = tuple(sorted(int(x) for x in line.split()))
        else:
            continue
        if K is None or len(v) == K: sets.add(v)
for v in sorted(sets): print(" ".join(map(str, v)))
