"""Construct an exact interval when each base-p layer has fewer than p speed-slot pairs."""

import argparse
from fractions import Fraction
from math import gcd


def layer_window(speeds, modulus, slots=1):
    """Return (center, minimum clearance, left, right) at target 1/(k+2)."""
    speeds = tuple(sorted(set(speeds)))
    if not speeds or speeds[0] <= 0 or modulus < 2 or slots < 1:
        raise ValueError("Use positive speeds, a modulus of at least two, and a positive slot count.")
    layers = {}
    for speed in speeds:
        level, unit = 0, speed
        while unit % modulus == 0:
            level += 1
            unit //= modulus
        if gcd(unit, modulus) != 1:
            return None
        layers.setdefault(level, []).append(unit)
    if any(len(layer) * slots >= modulus for layer in layers.values()):
        return None

    # D divides the final denominator and is coprime to the final numerator.
    # Since every 2*p*v is smaller than D, equality at b/(2*p) is impossible.
    largest = speeds[-1]
    denominator = 2*modulus*largest + 1
    time = Fraction(1, denominator)
    for level in range(max(layers), -1, -1):
        blocked = set()
        for unit in layers.get(level, ()):
            # A bad digit j has an integer label E ≡ unit*j (mod p),
            # with -unit*time - b/2 < E < -unit*time + b/2.
            first_label = (-unit*time - Fraction(slots, 2)) // 1 + 1
            inverse = pow(unit, -1, modulus)
            for label in range(first_label, first_label + slots):
                blocked.add(label * inverse % modulus)
        digit = next(j for j in range(modulus) if j not in blocked)
        time = (time + digit) / modulus

    clearance = min(min((time*v) % 1, (-time*v) % 1) for v in speeds)
    if clearance <= Fraction(slots, 2*modulus):
        raise ArithmeticError("Constructed center failed the strict layer bound.")
    target = Fraction(1, len(speeds)+2)
    if clearance <= target:
        return None
    radius = min(time, (clearance-target) / largest)
    left, right = time-radius, time+radius
    for v in speeds:
        lap = (v*left) // 1
        if not lap+target <= v*left <= v*right <= lap+1-target:
            raise ArithmeticError("A speed crosses a forbidden band inside the interval.")
    return time, clearance, left, right


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--slots", type=int, default=1)
    parser.add_argument("modulus", type=int)
    parser.add_argument("speeds", nargs="+", type=int)
    args = parser.parse_args()
    try:
        interval = layer_window(args.speeds, args.modulus, args.slots)
    except ValueError as error:
        parser.error(str(error))
    if interval is None:
        print("The layer test did not certify this instance.")
    else:
        time, clearance, left, right = interval
        print(f"Time {time}, clearance {clearance}, surviving interval [{left}, {right}].")
