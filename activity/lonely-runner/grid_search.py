"""Classify pair grids for a speed set, or exhaust bounded slower speeds."""

import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import ceil, floor, gcd


def witnesses(speeds, q):
    """Represent symmetric witnesses a and q-a by 1 <= a <= q/2."""
    runners = len(speeds) + 1
    return [a for a in range(1, q // 2 + 1)
            if all(runners * min(a*v % q, -a*v % q) >= q for v in speeds)]


@lru_cache(maxsize=None)
def windows(speeds, runners):
    """Closed intervals on [0,1] clearing the specified fixed threshold."""
    if not speeds:
        return [(Fraction(0), Fraction(1))]
    v = speeds[-1]
    old = windows(speeds[:-1], runners)
    bands = [(Fraction(k*runners + 1, v*runners),
              Fraction((k+1)*runners - 1, v*runners)) for k in range(v)]
    result = []
    i = j = 0
    while i < len(old) and j < len(bands):
        left = max(old[i][0], bands[j][0])
        right = min(old[i][1], bands[j][1])
        if left <= right:
            result.append((left, right))
        if old[i][1] < bands[j][1]:
            i += 1
        else:
            j += 1
    return result


def misses_grid(intervals, q):
    return all(ceil(left*q) > floor(right*q) for left, right in intervals)


def survey(m, limit):
    """The largest speed is unbounded. Only slower speeds are <= limit."""
    cores = with_missed_pair = with_all_missed = missed_by_every_pair = 0
    last_any = last_all = 0
    example_all = None
    for core in combinations(range(1, limit+1), m-1):
        cores += 1
        feasible = windows(core, m+1)
        width = max((right-left for left, right in feasible), default=0)
        if width == 0:
            raise ValueError(f"No positive-width interval for {core}")
        # Larger denominators must place some a/q in the widest closed interval.
        cutoff = ceil(1 / width)
        bad = {q for q in range(core[-1]+1+core[0], cutoff)
               if misses_grid(feasible, q)}
        # On q=V+u the distances of u and V agree, so the core suffices.
        candidates = {q-u for q in bad for u in core if q-u > core[-1]}
        for largest in candidates:
            if gcd(*core, largest) != 1:
                continue
            with_missed_pair += 1
            last_any = max(last_any, largest)
            if all(largest+u in bad for u in core):
                with_all_missed += 1
                speeds = core + (largest,)
                if largest > last_all:
                    last_all, example_all = largest, speeds
                if not any(witnesses(speeds, u+v) for u,v in combinations(core, 2)):
                    missed_by_every_pair += 1
    windows.cache_clear()
    return (m, cores, with_missed_pair, last_any, with_all_missed,
            last_all, example_all, missed_by_every_pair)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--speeds", type=int, nargs="+")
    group.add_argument("--slower-limit", type=int)
    parser.add_argument("--min-count", type=int, default=2)
    parser.add_argument("--max-count", type=int, default=7)
    args = parser.parse_args()
    if args.speeds:
        speeds = sorted(args.speeds)
        if len(speeds) < 2 or min(speeds) < 1 or len(set(speeds)) != len(speeds):
            parser.error("Specify at least two distinct positive speeds.")
        for u,v in combinations(speeds, 2):
            print((u,v), "q =", u+v, "numerators up to symmetry =", witnesses(speeds, u+v))
    else:
        if args.slower_limit < 1 or not 2 <= args.min_count <= min(args.max_count, args.slower_limit+1):
            parser.error("No feasible speed counts in the requested range.")
        print("m cores any-fail max-V-any all-fastest-fail max-V-all example all-pairs-fail")
        for m in range(args.min_count, min(args.max_count, args.slower_limit+1)+1):
            print(*survey(m, args.slower_limit), flush=True)
