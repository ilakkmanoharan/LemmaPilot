"""Exhaust the finite prime range in the four-speed pairwise grid theorem."""

from itertools import combinations_with_replacement
from math import isqrt


def middle_fifth_mask(modulus, speed):
    """Bit a records whether a/modulus has clearance at least 1/5."""
    mask = 0
    for a in range(1, modulus // 2 + 1):
        residue = (a * speed) % modulus
        if 5 * min(residue, modulus - residue) >= modulus:
            mask |= 1 << a
    return mask


def exceptional_triples(prime):
    # Scale the first speed to 1, take absolute residues, and sort the other two.
    speeds = range(1, prime // 2 + 1)
    masks = {speed: middle_fifth_mask(prime, speed) for speed in speeds}
    return [
        (1, second, third)
        for second, third in combinations_with_replacement(speeds, 2)
        if masks[1] & masks[second] & masks[third] == 0
    ]


if __name__ == "__main__":
    tested = 0
    exceptions = {}
    for prime in range(2, 1001):
        if any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
            continue
        size = prime // 2
        tested += size * (size + 1) // 2
        failures = exceptional_triples(prime)
        if failures:
            exceptions[prime] = failures
    print(f"Tested {tested:,} normalized triples.")
    for prime, triples in exceptions.items():
        print(prime, triples)
