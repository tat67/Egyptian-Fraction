"""Positive controls, comparisons with exhaustive enumeration, and rejection tests."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from compact import decode, encode
from run import HERE, MAXIMUM, build, check_witness, require, unpack


def uleb(x):
    out = bytearray()
    while x >= 128:
        out.append((x & 127) | 128)
        x >>= 7
    out.append(x)
    return bytes(out)


def test_rejections(tmp):
    check = build("check", tmp)
    raw = tmp / "a10"
    unpack(10, raw)
    data = raw.read_bytes()
    header = b"AE2" + uleb(22794)
    require(data.startswith(header + b"P"), "unexpected first record")
    cases = [
        ("wrong cap", b"AE2" + uleb(60592), "wrong proof file"),
        ("overflow", header + b"B" + b"\xff" * 5, "invalid integer"),
        ("invalid edge", header + b"B" + uleb(3124), "invalid split"),
        ("repeated branch", header + b"B\0B\0", "invalid split"),
        ("premature leaf", header + b"E", "unassigned shared denominator"),
        ("excessive price", header + b"P" + uleb(1 << 24), "invalid price"),
        ("unsupported cut", header + b"C" + bytes(3124), "insufficient bound"),
        ("truncated prices", data[:100], "invalid integer"),
        ("trailing bytes", data + b"E", "extra data"),
    ]
    for label, payload, reason in cases:
        result = subprocess.run([check, "10"], input=payload, capture_output=True)
        require(result.returncode == 1 and reason in result.stderr.decode(),
                f"{label} did not fail as expected, got {result.stderr!r}")
    print(f"PASS  rejected {len(cases)} invalid proof streams")
    bad = tmp / "bad.txt"
    for text in ["1,1,22795", "0,22795", "1,22794", "1,x,22795", "1,22795"]:
        bad.write_text(text, encoding="ascii")
        try:
            check_witness(bad, 10, "negative test")
        except ValueError:
            continue
        raise ValueError("accepted an invalid witness")
    print("PASS  rejected 5 invalid witness files")


def main():
    for n, k in MAXIMUM.items():
        data = (HERE / f"shared-{n}.txt").read_text(encoding="ascii")
        terms = list(map(int, data.split()))
        digits = encode(k, terms)
        restored = " ".join(map(str, decode(k, digits))) + "\n"
        require(restored == data, f"compact representation failed for {n}")
        print(f"PASS  {len(terms)} shared omissions round-trip in {len(digits)} digits",
              flush=True)
    with TemporaryDirectory(prefix="a101877-tests-") as work:
        tmp = Path(work)
        subprocess.run([build("controls", tmp), HERE.parent / "witnesses"], check=True)
        test_rejections(tmp)


if __name__ == "__main__":
    main()
