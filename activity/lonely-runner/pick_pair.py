"""Select a pair and an exact time for distinct positive rational speeds."""

import argparse
from fractions import Fraction
from itertools import chain, combinations
from math import ceil, floor, gcd, lcm

from grid_search import windows


def distance(phase):
    return min(phase % 1, (-phase) % 1)


def short_grid(speeds):
    """Find a slower pair using a divisor d <= 2N of its sum."""
    n = len(speeds) + 1
    candidates = []
    for d in range(2, 2*n+1):
        residues = {min(v % d, -v % d) for v in speeds}
        if 0 in residues:
            continue
        if d <= n:
            candidates.append((d, Fraction(1, d), "short denominator"))
            continue
        for c in range(1, d//2+1):
            if c not in residues and gcd(c, d) == 1:
                inverse = pow(c, -1, d)
                candidates.append((d, Fraction(min(inverse, d-inverse), d), "missing signed residue"))
                break
    preferred = [(speeds[i], speeds[-2]) for i in (0, 1, 3, 5) if i < len(speeds)-2]
    others = (pair for pair in combinations(speeds[:-1], 2) if pair not in preferred)
    for pair in chain(preferred, others):
        for d, time, method in candidates:
            if sum(pair) % d == 0:
                return pair, time, method
    return None


def select_integer_pair(speeds):
    """Return a witness, or None if the full one-period search proves failure."""
    quick = short_grid(speeds)
    if quick is not None:
        return quick
    core = speeds[:-1]
    fastest = speeds[-1]
    target = Fraction(1, len(speeds)+1)
    intervals = [(left, right) for left, right in windows(core, len(speeds)+1)
                 if left <= Fraction(1, 2)]
    if len(core) >= 2:
        for left, right in intervals:
            if distance(fastest*left) < target:
                continue
            u = next(v for v in core if (v*left) % 1 == target)
            w = next(v for v in core if (v*right) % 1 == 1-target)
            if w == u:
                w = next(v for v in core if v != u)
            a = floor(u*left) + floor(w*left) + 1
            time = Fraction(a, u+w)
            if distance(fastest*time) >= target:
                return (u, w), time, "slower interval endpoints"

    # If the premise about the fastest grids is false, a fastest grid can
    # enter a slow interval even when the preselected slower pair misses.
    for left, right in intervals:
        for u in core:
            q = u + fastest
            a = ceil(left*q)
            if a <= floor(right*q):
                return (u, fastest), Fraction(a,q), "fastest pair in slower interval"
    return None


def pick_pair(values):
    speeds = sorted(map(Fraction, values))
    if len(speeds) < 2 or speeds[0] <= 0 or len(set(speeds)) != len(speeds):
        raise ValueError("Supply at least two distinct positive relative speeds.")
    denominator = lcm(*(v.denominator for v in speeds))
    multiples = [int(v*denominator) for v in speeds]
    scale = Fraction(gcd(*multiples), denominator)
    normalized = tuple(int(v/scale) for v in speeds)
    answer = select_integer_pair(normalized)
    if answer is None:
        return None
    (u,w), t, method = answer
    pair = tuple(sorted((u*scale, w*scale)))
    time = t/scale
    clearance = min(distance(v*time) for v in speeds)
    if (time*sum(pair)).denominator != 1 or clearance < Fraction(1, len(speeds)+1):
        raise ArithmeticError("Pair witness failed exact verification.")
    return pair, time, clearance, method


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("speeds", nargs="+", help="integer or fraction such as 3/2")
    try:
        result = pick_pair(parser.parse_args().speeds)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    if result:
        (u,w), time, clearance, method = result
        print(f"Pair ({u}, {w}), time {time}, clearance {clearance}. Rule: {method}.")
    else:
        print("No pair or time reaches the target for these speeds.")
