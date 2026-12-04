"""Certify fastest-pair grids for m=18..21 and all slower speeds at most 20."""

from fractions import Fraction
from itertools import combinations
from math import gcd


def distance_numerator(numerator, denominator):
    residue = numerator % denominator
    return min(residue, denominator - residue)


def seed_bound(core, a, d):
    """Return a sufficient fastest speed from rounding the seed time a/d."""
    target_denominator = len(core) + 2
    slopes = []
    for v in core:
        margin = target_denominator * distance_numerator(a * v, d) - d
        if margin <= 0:
            return None
        slopes.append(Fraction(target_denominator * v, margin))
    slope = max(slopes)
    bound = core[-1] + 1
    for residue in range(d):
        bounds = []
        for partner in core:
            error = distance_numerator(a * (residue + partner), d)
            required_q = (slope.numerator * error + slope.denominator - 1) // slope.denominator
            bounds.append(required_q - partner)
        bound = max(bound, min(bounds))
    return bound


def certified_cutoff(core):
    cutoff = None
    for d in range(2, 2 * core[-1] + 1):
        for a in range(1, d // 2 + 1):
            if gcd(a, d) != 1:
                continue
            bound = seed_bound(core, a, d)
            if bound is not None and (cutoff is None or bound < cutoff):
                cutoff = bound
    if cutoff is None:
        raise ValueError(f"No strict seed found for {core}")
    return cutoff


def has_fastest_pair(core, fastest):
    target_denominator = len(core) + 2
    for partner in core:
        q = fastest + partner
        for a in range(1, q // 2 + 1):
            if all(target_denominator * distance_numerator(a * v, q) >= q for v in core):
                return True
    return False


if __name__ == "__main__":
    for m in (18, 19, 20, 21):
        cores = 0
        finite_checks = 0
        largest_cutoff = 0
        for core in combinations(range(1, 21), m - 1):
            cores += 1
            cutoff = certified_cutoff(core)
            largest_cutoff = max(largest_cutoff, cutoff)
            for fastest in range(core[-1] + 1, cutoff):
                finite_checks += 1
                if not has_fastest_pair(core, fastest):
                    raise ValueError(f"No fastest-pair witness for {core + (fastest,)}")
        print(f"m={m}  cores={cores}  largest_cutoff={largest_cutoff}  finite_checks={finite_checks}")
