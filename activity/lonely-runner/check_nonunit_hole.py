"""Construct a fastest-pair witness for one missing nonunit speed."""

from math import gcd


def fastest_pair(N, s, V):
    """Return (partner, numerator, denominator) for the integer-speed theorem."""
    complement = (-V) % N
    if complement not in (0, s):
        q = V + complement
        return complement, q // N, q
    if 2 * s >= N:
        b = (-V) % s
        if b:
            q = V + b
            return b, q // s, q
        b = (N // s) * s - 1
        q = V + b
        return b, (q + 1) // s, q

    c = N - s
    L = next(i for i in range(c, N) if gcd(i, s) == 1)
    p = -pow(L, -1, s) % s
    if V == 2 * N - s:
        e = 1
        b = (L - V) % s
    else:
        k = (V + s) // N
        e = (k + 2) // 2
        b = N - 1 - (N - 1 - e * L + V) % s
    q = V + b
    assert (p * q + e) % s == 0
    assert q <= 2 * N * e and N * e * L <= q * c
    return b, (p * q + e) // s, q


if __name__ == "__main__":
    checked = 0
    for N in range(4, 101):
        for s in range(2, N):
            if gcd(s, N) == 1:
                continue
            core = [v for v in range(1, N) if v != s]
            for V in range(N, 12 * N + 1):
                b, a, q = fastest_pair(N, s, V)
                if b not in core or q != V + b:
                    raise ValueError((N, s, V, b))
                for v in (*core, V):
                    residue = a * v % q
                    if N * min(residue, q - residue) < q:
                        raise ValueError((N, s, V, v, a, q))
                checked += 1
    print(f"{checked:,} witness constructions checked.")
