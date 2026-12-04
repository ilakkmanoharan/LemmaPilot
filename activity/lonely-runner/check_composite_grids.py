"""Enumerate primitive three-residue grid obstructions through modulus 256."""

from itertools import combinations_with_replacement
from math import gcd

from check_prime_grids import middle_fifth_mask


def small_moduli():
    tested = 0
    failures = {}
    for modulus in range(2, 257):
        speeds = range(1, modulus // 2 + 1)
        masks = {speed: middle_fifth_mask(modulus, speed) for speed in speeds}
        for x, y, z in combinations_with_replacement(speeds, 3):
            if gcd(x, y, z, modulus) != 1:
                continue
            tested += 1
            if masks[x] & masks[y] & masks[z] == 0:
                failures.setdefault(modulus, []).append((x, y, z))
    return tested, failures


def fastest_pair_exceptions(failures):
    for modulus, triples in failures.items():
        for x, y, z in triples:
            w = modulus - z
            if not x < y < z < w:
                continue
            speeds = (x, y, z, w)
            for partner in (x, y):
                denominator = partner + w
                mask = (1 << (denominator // 2 + 1)) - 1
                for speed in speeds:
                    mask &= middle_fifth_mask(denominator, speed)
                if mask:
                    numerator = (mask & -mask).bit_length() - 1
                    yield speeds, (numerator, denominator)
                    break
            else:
                raise ValueError(f"All pairs involving fastest speed fail for {speeds}")


if __name__ == "__main__":
    tested, failures = small_moduli()
    print(f"Tested {tested:,} primitive sorted residue triples.")
    for modulus, triples in failures.items():
        print(modulus, triples)
    for speeds, (a, q) in sorted(fastest_pair_exceptions(failures)):
        print(speeds, f"{a}/{q}")
