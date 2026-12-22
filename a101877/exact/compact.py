"""Transport the shared omissions as one decimal string per target."""

import argparse
from pathlib import Path

LIMITS = {10: 22795, 11: 60593}


def encode(maximum, terms):
    # Descending gaps, with every 999 meaning "subtract 999 and continue".
    if not terms:
        raise ValueError("empty omissions")
    parts = []
    for x in reversed(terms):
        if not 0 < x < maximum:
            raise ValueError("expected increasing omissions below the maximum")
        q, r = divmod(maximum - x, 999)
        parts.append("999" * q + f"{r:03d}")
        maximum = x
    return "".join(parts)


def decode(maximum, digits):
    if not (digits.isascii() and digits.isdecimal() and len(digits) % 3 == 0):
        raise ValueError("expected groups of three decimal digits")
    if digits.startswith("000"):
        raise ValueError("the maximum must be retained")
    terms = []
    for i in range(0, len(digits), 3):
        step = int(digits[i:i + 3])
        maximum -= step
        if step != 999:
            terms.append(maximum)
    if digits.endswith("999") or maximum <= 0 or any(x <= y for x, y in zip(terms, terms[1:])):
        raise ValueError("invalid or incomplete gaps")
    return terms[::-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=LIMITS)
    parser.add_argument("digits", nargs="?", help="decode this string instead of encoding")
    args = parser.parse_args()
    bound = LIMITS[args.n]
    if args.digits is None:
        data = Path(__file__).with_name(f"shared-{args.n}.txt").read_text(encoding="ascii")
        print(encode(bound, list(map(int, data.split()))))
    else:
        print(*decode(bound, args.digits))


if __name__ == "__main__":
    main()
