"""Brute-force the fastest grids of the family and check the slower witness."""

import argparse
from fractions import Fraction


def distance(x):
    return min(x % 1, -x % 1)


def check(s):
    n = s + 2
    core = [*range(1, s), s + 1]
    fastest = Fraction(2*s + 3, 2)
    time = Fraction(1, s)
    assert min(distance(v*time) for v in [*core, fastest]) == time > Fraction(1, n)
    for b in core:
        q = 2*s + 3 + 2*b
        # q is odd, so 2k/q at this partner visits every a/q modulo one.
        for a in range(1, q//2 + 1):
            if all(n * min(a*v % q, -a*v % q) >= q for v in core):
                k = a * pow(2, -1, q) % q
                witness = Fraction(2*k, q)
                assert (fastest+b)*witness == k
                assert all(distance(v*witness) >= Fraction(1,n) for v in [*core, fastest])
                return True
    return False


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-s", type=int, default=120)
    limit = parser.parse_args().max_s
    if limit < 3:
        parser.error("max-s must be at least 3")
    failures = []
    for s in range(3, limit+1):
        success = check(s)
        if success != (s % 30 != 0):
            raise ValueError(f"Classification disagrees at s={s}")
        if not success:
            failures.append(s)
    print(f"Checked {limit-2} parameters. All fastest grids failed at {failures}.")
