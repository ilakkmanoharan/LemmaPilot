"""Compare the two cyclotomic value families through an inclusive cap."""
from math import isqrt

CAP = 10**24
PRIMES = [
    exponent for exponent in range(5, CAP.bit_length() + 2, 2)
    if all(exponent % divisor for divisor in range(2, isqrt(exponent) + 1))
]


def values(alternating):
    for exponent in PRIMES:
        base = 2
        sign = 1 if alternating else -1
        while True:
            value = (base**exponent + sign) // (base + sign)
            if value > CAP:
                break
            yield value
            base += 1


def main():
    repunits = set(values(False))
    hits = set()
    checked = 0
    for value in values(True):
        checked += 1
        if value in repunits:
            hits.add(value)
    print(f"Cap: {CAP}")
    print(f"Distinct repunit values: {len(repunits)}")
    print(f"Alternating evaluations: {checked}")
    print(f"Intersections: {sorted(hits)}")


if __name__ == "__main__":
    main()
