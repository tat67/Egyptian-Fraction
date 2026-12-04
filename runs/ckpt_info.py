#!/usr/bin/env python3
"""Print the open nodes of a solver checkpoint (depth, weight = fraction of the tree below the node).
usage: runs/ckpt_info.py FILE.ckpt"""
import struct, sys
f = open(sys.argv[1], "rb")
hdr = struct.unpack("<8Q", f.read(64)); done, cpu, wall = struct.unpack("<3d", f.read(24))
K, F, cnt = hdr[1], hdr[2], hdr[4]
print(f"K={K} free={F} open={cnt} nodes={hdr[5]} closed={hdr[6]} branched={hdr[7]} done={done:.6f} cpu={cpu:.0f}s wall={wall:.0f}s")
tot = 0.0; rows = []
for i in range(cnt):
    depth, = struct.unpack("<i", f.read(4)); w, = struct.unpack("<d", f.read(8)); fx = f.read(F)
    nfix = sum(1 for b in fx if b != 0); tot += w; rows.append((depth, w, nfix))
rows.sort()
for d, w, nf in rows: print(f"  depth={d:3d} weight={w:.3e} fixed={nf}")
print(f"open weight total={tot:.6f}  done+open={done+tot:.9f}")
