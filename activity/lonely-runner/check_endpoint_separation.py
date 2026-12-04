"""Replay two-time certificates from the C++ survey's verbose output on stdin."""

import sys
from fractions import Fraction
from itertools import combinations

from grid_search import windows


def circle_distance(x):
    return min(x % 1, -x % 1)


def check_tuple(speeds):
    radius = Fraction(1, len(speeds) + 1)
    retained, fastest = speeds[:-1], speeds[-1]
    intervals = windows(retained, len(speeds) + 1)
    endpoints = sorted({t for interval in intervals for t in interval})
    for left, right in combinations(endpoints, 2):
        if circle_distance(fastest * (right - left)) < 2 * radius:
            continue
        if not all(circle_distance(v * t) >= radius for v in retained for t in (left, right)):
            raise ArithmeticError("Selected endpoint fails a retained speed.")
        witness = max((left, right), key=lambda t: circle_distance(fastest * t))
        if not all(circle_distance(v * witness) >= radius for v in speeds):
            raise ArithmeticError("Selected witness fails exact full-tuple validation.")
        wide = any(fastest * (r - l) >= 2 * radius for l, r in intervals)
        return left, right, witness, wide
    raise ValueError(f"No endpoint pair certifies {speeds}.")


def main(lines):
    tuples = []
    expected = {}
    for line in lines:
        if line.startswith("fastest_fails_tuple "):
            tuples.append(tuple(map(int, line.split()[1:])))
        elif line.startswith("m="):
            row = dict(item.split("=") for item in line.split())
            m = int(row["m"])
            if m in expected:
                raise ValueError(f"Repeated summary for m={m}.")
            expected[m] = int(row["fastest_fails"])
    if (not expected or len(set(tuples)) != len(tuples)
            or any(len(s) not in expected for s in tuples)
            or any(sum(len(s) == m for s in tuples) != n for m, n in expected.items())):
        raise ValueError("Supply the complete survey output with its show_failures argument.")
    width_count = 0
    for s in tuples:
        left, right, witness, wide = check_tuple(s)
        width_count += wide
        print(f"{s}: endpoints {left}, {right}; witness {witness}")
    print(f"Endpoint pairs certified {len(tuples)} tuples. Width alone certified {width_count}.")


if __name__ == "__main__":
    main(sys.stdin)
