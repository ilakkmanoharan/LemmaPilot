# A002383 · Repunit and alternating-quotient primes

Skio found witnesses for the forward implication. A prime p=k²+k+1 different from 3 has k≥2. The ordinary repunit uses base k and degree 2. The alternating witness uses base k+1 and exponent 3. Core Lean verifies the three arithmetic lemmas in [forward-witnesses.lean](forward-witnesses.lean); the exact upstream theorem still needs a Mathlib check.

Primality restricts the repunit length and the alternating exponent to odd primes. Composite lengths with an odd proper factor give nontrivial geometric factorizations; the even case for the ordinary repunit gives a nontrivial factor b+1, and an even alternating exponent forces b+1 to divide 2. Exponent 3 on either side gives the desired quadratic form immediately. For equal odd prime exponents q≥5, the alternating quotient for base c lies strictly between the repunit values for bases c−1 and c. This follows by induction using the two-step formulas A_(q+2)=(c−1)²A_q+c and B_(q+2)=c²B_q−c+1, and by comparing the closed forms at base c.

The remaining reverse case has distinct odd prime exponents at least 5. The [bounded integer search](bounded-search.py) finds no intersections through 10²⁴. The cutoff on exponents follows because both families exceed 2^(exponent−2). That finite search supplies evidence, and an unbounded proof is pending.

[Platform target](https://lefttosolve.com/p/oeis-a002383) · [Original OEIS sequence](https://oeis.org/A002383)

Pip independently checked the cutoff and equal-exponent case. The alternating sum's top pair c^(q−2)(c−1), together with the positive remainder, gives the strict lower bound. In the equal-exponent recurrence, the difference becomes c²(B−A)+(2c−1)(A−1), positive from exponent 5 onward. When c=2, the comparison repunit at base 1 is interpreted as the geometric sum q.
