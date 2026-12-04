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


def check_input(s, fastest):
    if s < 3 or fastest <= s+1:
        raise ValueError("Use s ≥ 3 and a fastest speed strictly greater than s+1.")


def select_grid(s, fastest, b):
    """Decide this partner's grid for any reduced rational fastest speed."""
    check_input(s, fastest)
    if not 1 <= b <= s+1 or b == s:
        raise ValueError("The partner must belong to 1,...,s-1,s+1.")
    P, Q = fastest.numerator, fastest.denominator
    q = P+Q*b

    def lift(A):
        k = A*pow(Q, -1, q) % q
        return Witness(b, k, Fraction(Q*k, q))

    for d in (s, s+2):
        if q % d == 0:
            return lift(q//d)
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
        return lift(A)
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
    for Q in range(1, 10):
        hits = misses = 0
        for s in range(3, 29):
            for offset in range(1, 3*Q+1):
                if gcd(offset, Q) != 1:
                    continue
                fastest = Fraction(Q*(s+1)+offset, Q)
                if Q > 1:
                    left, right, center = check_shift_fallback(s, fastest)
                    best = max(distance(fastest*(Fraction(1, s)+k)) for k in range(Q))
                    if distance(fastest*center) != best or not left < center < right:
                        raise AssertionError((s, fastest, center, best))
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

    odd_example = Fraction(1328, 3)
    for b in partners(330):
        if select_grid(330, odd_example, b) is not None or direct_grid(330, odd_example, b):
            raise AssertionError("Unexpected fastest-pair witness in the 1328/3 case.")
    left, right, center = check_shift_fallback(330, odd_example)
    if center != Fraction(1, 330) or not left < center < right:
        raise AssertionError("The 1328/3 fallback failed.")
    # Intersect all closed lap bands independently of the small-unit criterion.
    from grid_search import windows

    for s in range(3, 25):
        for m in range(2, 9):
            speeds = (*partners(s), s*m)
            positive = any(left < right for left, right in windows(speeds, s+2))
            constructed = integer_multiple_interval(s, Fraction(s*m))
            if positive != (constructed is not None):
                raise AssertionError((s, m, positive, constructed))
    print("Positive-interval classification matched exact band intersections on 154 integer replacements.")
    print("All 330 fastest grids failed for V=1328/3, with a surviving interval around 1/330.")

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


def distance(x):
    return min(x % 1, -x % 1)


def interval_from_center(s, fastest, t, clearance):
    target = Fraction(1, s+2)
    radius = (clearance-target)/fastest
    left, right = t-radius, t+radius
    if left < 0 or radius <= 0:
        raise ArithmeticError("Expected a positive interval of nonnegative times.")
    for v in chain(partners(s), (fastest,)):
        # A single closed good band must contain the entire interval of phases.
        lap = (v*left)//1
        if not (lap+target <= v*left <= v*right <= lap+1-target):
            raise ArithmeticError("The interval crosses a forbidden phase.")
    return left, right, t


def check_shift_fallback(s, fastest):
    """Choose the grid phase closest to half a lap by one modular inversion."""
    P, Q = fastest.numerator, fastest.denominator
    seed = Fraction(1, s)
    if Q == 1:
        if P % s == 0:
            raise ValueError("The fastest runner meets the observer at every time on this slower pair grid.")
        k = 0
    else:
        desired = Fraction(Q, 2) - Fraction(P, s)
        nearest = (desired + Fraction(1, 2))//1
        k = nearest*pow(P, -1, Q) % Q
    time = seed+k
    if distance(fastest*time) < seed:
        raise ArithmeticError("Translation failed the fastest-runner clearance bound.")
    return interval_from_center(s, fastest, time, seed)


def integer_multiple_interval(s, fastest):
    """For V=m*s, strict clearance is equivalent to a unit between 2 and 2m−1."""
    m = fastest.numerator//s
    w = next((w for w in range(2, min(2*m-1, s+1)+1) if gcd(w, s) == 1), None)
    if w is None:
        return None
    a = -pow(w, -1, s) % s
    q = (s+2)*m-1
    time = Fraction(a, s)+Fraction(1, s*q)
    clearance = min(distance(v*time) for v in chain(partners(s), (fastest,)))
    return interval_from_center(s, fastest, time, clearance)


def print_interval(s, fastest, slower_pair=False):
    if fastest.denominator == 1 and fastest.numerator % s == 0:
        if slower_pair:
            print(f"The pair (1, {s-1}) fails at every numerator. Use --interval to test for a positive interval.")
            return
        window = integer_multiple_interval(s, fastest)
        if window is None:
            print(f"Maximum clearance {Fraction(1, s+2)}. No positive-length interval survives.")
        else:
            left, right, time = window
            print(f"Surviving window [{left}, {right}]. Interior witness {time}.")
        return
    fallback = check_band_fallback if s >= 4 and fastest <= s+2 else check_shift_fallback
    left, right, time = fallback(s, fastest)
    print(f"Surviving window [{left}, {right}]. Slower pair (1, {s-1}), time {time}, clearance {Fraction(1, s)}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("s", nargs="?", type=int)
    parser.add_argument("fastest", nargs="?", help="positive fraction P/Q")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--partner", type=int, help="test this fastest partner only")
    selection.add_argument("--slower-pair", action="store_true", help="construct the slower pair and surviving interval directly")
    selection.add_argument("--interval", action="store_true", help="construct a positive interval or identify a tight integer case")
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        if args.slower_pair or args.interval or any(x is not None for x in (args.s, args.fastest, args.partner)):
            parser.error("--self-check runs independently of speed arguments.")
        self_check()
        return
    if args.s is None or args.fastest is None:
        parser.error("Supply s and the fastest speed P/Q.")
    try:
        s, fastest = args.s, Fraction(args.fastest)
        check_input(s, fastest)
        if args.slower_pair or args.interval:
            print_interval(s, fastest, slower_pair=args.slower_pair)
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
    print_interval(s, fastest)


if __name__ == "__main__":
    main()
