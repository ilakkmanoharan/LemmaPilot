"""Select a pair for speeds 1,...,s-1,s+1 and a rational fastest speed."""

import argparse
from fractions import Fraction
from itertools import chain
from math import gcd
from typing import NamedTuple


class Witness(NamedTuple):
    partner: int
    numerator: int
    time: Fraction


def partners(s):
    return chain(range(1, s), (s+1,))


def check_input(s, fastest, slower_only=False):
    if s < 4 or (s % 2 and not slower_only):
        raise ValueError("Use s ≥ 4. Testing fastest partners requires even s.")
    if fastest <= s+1 or fastest.denominator % 2:
        raise ValueError("The fastest speed must exceed s+1 and have even reduced denominator.")


def select_grid(s, fastest, b):
    """Decide the grid of the specified partner using the modular criterion."""
    check_input(s, fastest)
    if not 1 <= b <= s+1 or b == s:
        raise ValueError("The partner must belong to 1,...,s-1,s+1.")
    P, Q = fastest.numerator, fastest.denominator
    q = P+Q*b
    # e>=1 and (s+2)e*w<=2q bound the unit representatives to test.
    for w in range(2, min(s+1, 2*q//(s+2))+1):
        if gcd(w, s) != 1:
            continue
        inverse = pow(w, -1, s)
        e = (q*inverse-1) % s+1
        if (s+2)*e >= q or (s+2)*e*w > 2*q:
            continue
        p = -inverse % s
        A = (p*q+e)//s
        k = A*pow(Q, -1, q) % q
        return Witness(b, k, Fraction(Q*k, q))
    return None


def verify(s, fastest, witness):
    b, k, t = witness
    if k < 0 or (fastest+b)*t != k:
        raise ArithmeticError("Witness is outside the specified pair grid.")
    for v in chain(partners(s), (fastest,)):
        x = v*t
        if min(x % 1, -x % 1) < Fraction(1, s+2):
            raise ArithmeticError(f"Speed {v} fails the clearance check at {t}.")


def direct_grid(s, fastest, b):
    """Independent enumeration over actual nonnegative pair numerators."""
    P, Q = fastest.numerator, fastest.denominator
    q = P+Q*b
    for k in range(1, q//2+1):
        # The fastest phase is P*k/q. A core phase is Q*k*v/q.
        numerators = chain((P*k,), (Q*k*v for v in partners(s)))
        if all((s+2)*min(n % q, -n % q) >= q for n in numerators):
            return True
    return False


def self_check():
    for Q in (2, 4, 6, 8):
        hits = misses = 0
        for s in range(4, 29, 2):
            for offset in range(1, 3*Q+1):
                if gcd(offset, Q) != 1:
                    continue
                fastest = Fraction(Q*(s+1)+offset, Q)
                for b in partners(s):
                    result = select_grid(s, fastest, b)
                    expected = direct_grid(s, fastest, b)
                    if expected != (result is not None):
                        raise AssertionError((s, fastest, b, result, expected))
                    if result is None:
                        misses += 1
                    else:
                        hits += 1
                        verify(s, fastest, result)
        print(f"Q={Q}: {hits} successful and {misses} failed grids matched direct enumeration.")

    s = 30030
    fastest = s+Fraction(5, 4)
    if any(select_grid(s, fastest, b) is not None for b in partners(s)):
        raise AssertionError("Unexpected fastest-pair witness in the 30030 case.")
    check_band_fallback(s, fastest)
    outside = s+Fraction(9, 4)
    if any(select_grid(s, outside, b) is not None for b in partners(s)):
        raise AssertionError("Unexpected fastest-pair witness for outside-band test.")
    left, right, t = check_shift_fallback(s, outside)
    print(f"s=30030, V={outside}: every fastest grid fails outside the band; shifted witness {t}.")
    # This velocity has V/s close to an integer, forcing the second choice.
    shifted = Fraction(401, 4)
    _, _, second = check_shift_fallback(20, shifted)
    if second != Fraction(1, 20)+2:
        raise AssertionError("The half-period shift was required.")
    print("s=30030, V=120125/4: all 30030 fastest grids fail; the slower pair gives t=1/30030.")


def check_band_fallback(s, fastest):
    N = s+2
    left = Fraction(s+3, (s+1)*N)
    right = Fraction(s+1, (s-1)*N)
    t = Fraction(1, s)
    if not (s+1 <= fastest <= N and left < t < right):
        raise ArithmeticError("The closed-window fallback is outside its hypotheses.")
    # In the band the full clearance at t is 1/s. Pair (1,s-1) has numerator one.
    for v in chain(partners(s), (fastest,)):
        x = v*t
        if min(x % 1, -x % 1) < t:
            raise ArithmeticError("The slower witness failed direct verification.")
    return left, right, t


def check_shift_fallback(s, fastest):
    """Integer shifts preserve the core. The two fastest phases are antipodal."""
    t0 = Fraction(1, s)
    t1 = t0+Fraction(fastest.denominator, 2)

    def distance(x):
        return min(x % 1, -x % 1)

    t = max((t0, t1), key=lambda u: distance(fastest*u))
    radius = (t0-Fraction(1, s+2))/fastest
    if (s*t).denominator != 1 or t-radius < 0 or radius <= 0:
        raise ArithmeticError("Shifted witness is outside the slower pair grid or time domain.")
    for v in chain(partners(s), (fastest,)):
        if distance(v*t) < t0:
            raise ArithmeticError("Shifted center failed exact clearance verification.")
        for endpoint in (t-radius, t+radius):
            if distance(v*endpoint) < Fraction(1, s+2):
                raise ArithmeticError("Shifted interval endpoint failed exact verification.")
    return t-radius, t+radius, t


def print_slower_pair(s, fastest):
    fallback = check_band_fallback if fastest <= s+2 else check_shift_fallback
    left, right, time = fallback(s, fastest)
    print(f"Surviving window [{left}, {right}]. Slower pair (1, {s-1}), time {time}, clearance {Fraction(1, s)}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("s", nargs="?", type=int)
    parser.add_argument("fastest", nargs="?", help="positive fraction P/Q")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--partner", type=int, help="test this fastest partner only")
    selection.add_argument("--slower-pair", action="store_true", help="construct the slower pair and surviving interval directly")
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        if args.slower_pair or any(x is not None for x in (args.s, args.fastest, args.partner)):
            parser.error("--self-check runs independently of speed arguments.")
        self_check()
        return
    if args.s is None or args.fastest is None:
        parser.error("Supply s and the fastest speed P/Q.")
    try:
        s, fastest = args.s, Fraction(args.fastest)
        check_input(s, fastest, slower_only=args.slower_pair)
        if args.slower_pair:
            print_slower_pair(s, fastest)
            return
        for b in (partners(s) if args.partner is None else (args.partner,)):
            result = select_grid(s, fastest, b)
            if result is not None:
                verify(s, fastest, result)
                print(f"Pair ({b}, {fastest}), numerator {result.numerator}, time {result.time}.")
                return
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    if args.partner is not None:
        print(f"The grid for pair ({args.partner}, {fastest}) fails.")
        return
    print("Every fastest-pair grid fails.")
    print_slower_pair(s, fastest)


if __name__ == "__main__":
    main()
