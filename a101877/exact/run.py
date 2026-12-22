"""Reproduce the computer-assisted proofs of A101877(10) and A101877(11)."""

import argparse
from fractions import Fraction
import hashlib
import lzma
from math import lcm
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

HERE = Path(__file__).resolve().parent
MAXIMUM = {10: 22795, 11: 60593}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def check_witness(path, n, label):
    """Exact rational and integer checks. Works even with python -O."""
    start = perf_counter()
    data = path.read_text(encoding="ascii").strip().split(",")
    require(all(x.isdecimal() for x in data), f"malformed witness in {path}")
    terms = list(map(int, data))
    require(terms[0] > 0 and terms[-1] == MAXIMUM[n], f"wrong range in {path}")
    require(all(x < y for x, y in zip(terms, terms[1:])), f"order or duplicates in {path}")
    total = sum(Fraction(1, x) for x in terms)
    require(total == n, f"rational sum failed for {path}")
    common = lcm(*terms)
    require(sum(common // x for x in terms) == n * common, f"integer sum failed for {path}")
    print(f"PASS  {label}  n={n}  terms={len(terms)}  max={terms[-1]}  "
          f"sum={total}  LCM digits={len(str(common))}  {perf_counter() - start:.3f} s",
          flush=True)


def build(name, tmp):
    flags = ["-std=c++17", "-O3", "-march=native", "-Wall", "-Wextra"]
    if name in ("prove", "find"):
        flags.append("-ffast-math")
    binary = tmp / name
    subprocess.run([os.environ.get("CXX", "g++"), *flags, HERE / (name + ".cpp"),
                    "-o", binary], check=True)
    return binary


def unpack(n, raw):
    archive = HERE / "proofs" / f"a{n}-{MAXIMUM[n] - 1}.ae2.xz"
    hashes = (archive.parent / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    require(f"{digest}  {archive.name}" in hashes, f"checksum mismatch for {archive}")
    with lzma.open(archive, "rb") as src, raw.open("wb") as dst:
        shutil.copyfileobj(src, dst, 1024 * 1024)


def run(args, tmp):
    start = perf_counter()
    if not args.upper_only:
        check = build("check", tmp)
    if args.rebuild:
        prove = build("prove", tmp)
    if args.reconstruct or args.search:
        find = build("find", tmp)
    print(f"Build time {perf_counter() - start:.3f} s", flush=True)
    for n in args.targets or MAXIMUM:
        k = MAXIMUM[n]
        name = f"witness_n{n}_max{k}.txt"
        original = HERE.parent / "witnesses" / name
        other = HERE / "reconstructed" / name
        check_witness(original, n, "first witness")
        check_witness(other, n, "alternate witness")
        if args.reconstruct:
            new = tmp / name
            subprocess.run([find, str(n), new, HERE / f"shared-{n}.txt"], check=True)
            require(new.read_bytes() == other.read_bytes(), f"reconstruction mismatch for n={n}")
            print(f"PASS  byte-identical reconstruction for n={n}", flush=True)
        if args.search:
            new = tmp / f"search-{n}.txt"
            subprocess.run([find, str(n), new], check=True)
            check_witness(new, n, "new search")
        if not args.upper_only:
            raw = tmp / f"a{n}.ae2"
            if args.rebuild:
                subprocess.run([prove, str(n), raw], check=True)
            else:
                unpack(n, raw)
            with raw.open("rb") as proof:
                subprocess.run([check, str(n)], stdin=proof, check=True)
            print(f"VERIFIED  a({n}) = {k}", flush=True)
        else:
            print(f"VERIFIED  a({n}) <= {k}  (upper bound only)", flush=True)
    print(f"Total wall time including builds {perf_counter() - start:.3f} s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*", type=int, metavar="N",
                        help="10 or 11, default both")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--upper-only", action="store_true",
                      help="skip the lower bounds, requires only Python by default")
    mode.add_argument("--rebuild", action="store_true",
                      help="generate and check fresh proof trees in place of the archives")
    parser.add_argument("--reconstruct", action="store_true",
                        help="recreate both alternate witnesses from the shared omissions")
    parser.add_argument("--search", action="store_true",
                        help="run the tuned witness search without reading saved omissions")
    args = parser.parse_args()
    if any(n not in MAXIMUM for n in args.targets):
        parser.error("targets must be 10 or 11")
    try:
        with TemporaryDirectory(prefix="a101877-") as tmp:
            run(args, Path(tmp))
    except (ValueError, OSError, EOFError, lzma.LZMAError, subprocess.CalledProcessError) as err:
        sys.exit(f"FAIL  {err}")


if __name__ == "__main__":
    main()
