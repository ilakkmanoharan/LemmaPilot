"""Independent finite checks for the fifteen-speed window argument."""

from fractions import Fraction
from functools import reduce
from itertools import combinations
from operator import and_


def good_time_sets(times, denominator, maximum_speed, strict):
    """One integer bitset per speed, indexed by rational time."""
    result = [0]
    for speed in range(1, maximum_speed + 1):
        mask = 0
        for i, time in enumerate(times):
            a, q = speed * time.numerator, time.denominator
            nearest = (2 * a + q) // (2 * q)
            distance = denominator * abs(a - q * nearest)
            if distance > q or (distance == q and not strict):
                mask |= 1 << i
        result.append(mask)
    return result


def check_direct_intersections():
    times = sorted({Fraction(a, q) for q in range(2, 97) for a in range(1, q)})
    base = good_time_sets(times, 15, 20, strict=False)
    strict = good_time_sets(times, 17, 360, strict=True)
    count = 0
    for speeds in combinations(range(1, 21), 14):
        if not reduce(and_, (base[v] for v in speeds)):
            raise ArithmeticError(f"No base witness on the grid for {speeds}")
        common = reduce(and_, (strict[v] for v in speeds))
        if not all(common & extra for extra in strict[1:]):
            raise ArithmeticError(f"A finite extra speed failed for {speeds}")
        count += 1
    print(f"{count:,} bounded cores, {count * 360:,} fifteen-speed cases passed")


def check_weight_obstruction():
    """Compute the minimum total blocked weight on every cell of the half period."""
    weights = [2] * 12 + [3] * 4 + [1] * 32
    endpoints = {Fraction(0), Fraction(1, 2)}
    for v in range(1, len(weights) + 1):
        for lap in range(v // 2 + 2):
            for sign in (-1, 1):
                boundary = Fraction(17 * lap + sign, 17 * v)
                if 0 < boundary < Fraction(1, 2):
                    endpoints.add(boundary)
    endpoints = sorted(endpoints)
    minimum = sum(weights)
    for left, right in zip(endpoints, endpoints[1:]):
        time = (left + right) / 2
        q = time.denominator
        blocked = 0
        for v, weight in enumerate(weights, 1):
            residue = time.numerator * v % q
            if 17 * min(residue, q - residue) <= q:
                blocked += weight
        minimum = min(minimum, blocked)
    if minimum != 5:
        raise ArithmeticError(f"Expected minimum blocked weight 5, found {minimum}")
    print(f"{len(endpoints) - 1:,} cells, minimum blocked weight {minimum}/{sum(weights)}")


if __name__ == "__main__":
    check_direct_intersections()
    check_weight_obstruction()
