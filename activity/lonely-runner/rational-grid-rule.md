# Which partner works for a rational fastest speed?

Use a stationary observer, even \(s\ge4\), and slower speeds \(B=\{1,\ldots,s-1,s+1\}\). The target is \(1/(s+2)\). Let the fastest speed be a reduced fraction \(V=P/Q>s+1\), with \(Q>0\). For a proposed partner \(b\in B\), put \(q=P+Qb\).

**Exact rule for odd \(q\).** List the positive integers \(x\equiv q\pmod s\) satisfying \((s+2)x\le2q\). The pair \((V,b)\) works if and only if at least one listed integer has a prime factor \(p\le s+1\) that does not divide \(s\). A successful grid contains an actual nonnegative time \(k/(V+b)\) where every speed clears the target. If \(Q\) is even, \(P\) and all the \(q\) are odd, so the rule decides every possible fastest partner. [Lean proof of the partner test and prime-factor equivalence](rational_grid_rule.lean)

**Constructing the numerator.** Given such \(x,p\), set \(e=x/p\) and take the least nonnegative \(j\equiv-p^{-1}\pmod s\). Then \(A=(jq+e)/s\) is integral. Choose \(k\equiv A Q^{-1}\pmod q\), with \(0\le k<q\). The time \(Qk/q\) has the same phases as \(A/q\) on the integer speeds, and \((V+b)Qk/q=k\) makes the fastest runner copy its partner’s distance. The selector uses an equivalent search over invertible residues. Each returned witness is checked against every speed. [Exact selector](select_rational_grid.py)

## Which slower pair to pick

For these slower speeds there is a direct fallback even when \(V\) is arbitrarily large. This part works for every integer \(s\ge4\), including odd \(s\), whenever \(P\) is odd and \(Q\) is positive and even. Pick **the pair \((1,s-1)\)**. Compare the fastest runner’s distance to the observer at
\[
T_0=1/s,\qquad T_1=1/s+Q/2.
\]
Keep the time \(T\) with larger distance. The shift \(Q/2\) is an integer, so every slower runner has the same distance at both times, at least \(1/s\). The fastest runner moves through an odd number of half laps, so one of its two distances is at least \(1/4\ge1/s\). Speed 1 attains \(1/s\). Both times are on the chosen pair’s grid because its speed sum is \(s\).

The full clearance at \(T\) exceeds the target. Each distance changes by at most \(V|t-T|\), so the closed interval of radius \((1/s-1/(s+2))/V\) about \(T\) clears every speed. This interval has positive length for every admissible \(V>s+1\). Under fastest-pair failure the endpoint theorem then gives survival of the entire slower-good component containing it. [Lean two-time construction and interval proof](translated_window.lean) · [Endpoint theorem](window_fallback.lean)

## Why the test is exact

Suppose the core clears at \(A/q\). Put \(N=s+2\). Among the \(N\) points \(jA/q\) for \(0\le j<N\), two lie at circular distance strictly below \(1/N\). Otherwise the circular gaps are all \(1/N\), which would force the even integer \(N\) to divide the odd integer \(q\). The difference of their indices must be the omitted speed \(s\), since every other index difference is retained. After reflection if needed there is an integer \(j\) with
\[
e=sA-qj\ge0,\qquad Ne<q.
\]
The integers \(j,s\) are coprime. A common factor \(g>1\) would make the retained speed \(s/g\) fail at the same time. Also \(e\ne0\), since otherwise \(s\mid q\).

Choose \(w\in[2,s+1]\) with \(jw\equiv-1\pmod s\). In passing from \(j/s\) to \(A/q=j/s+e/(sq)\), speed \(w\) advances toward its next integer by \(ew/(sq)<1/s\). Its remaining distance must be at least \(1/N\), so \(New\le2q\). The identity \(e=sA-qj\) gives \(ew\equiv q\pmod s\). Thus \(x=ew\) is in the list, and any prime factor of the unit \(w\ge2\) meets the test. [Lean necessity proof](half_integer_grids.lean)

Conversely, let \(x=ep\) meet the prime-factor test. Because \(s\) is even, \(p\ge3\), hence \(Ne<q\). At \(j/s\) every retained speed has a nonzero residue. During the shift to \(A/q\), every speed advances less than \(1/s\). Speeds starting at residues \(1,\ldots,s-2\) remain in the allowed band. A speed starting at residue \(s-1\) is congruent to \(p\pmod s\) and is at most \(p\), as \(2\le p\le s+1\). For those speeds \(Nep\le2q\) gives precisely the needed clearance at the upper end. This constructs the witness and proves sufficiency.

## An infinite family for every even denominator

Fix any even \(Q\ge2\). Take \(s\) to be any positive multiple of the product of the primes below \(4Q\). For every reduced fraction \(s+1<P/Q<s+2\), and every partner \(b\), we have \(q<2Q(s+2)\). Thus every listed \(x\) is strictly smaller than \(4Q\), and all of its prime factors divide \(s\). **Every fastest-pair grid fails.**

Nevertheless the slower pair \((1,s-1)\) supplies \(t=1/s\). The entire closed interval
\[
\left[\frac{s+3}{(s+1)(s+2)},\ \frac{s+1}{(s-1)(s+2)}\right]
\]
survives. Its endpoints come from speeds \(s+1\) and \(s-1\), and \(1/s\) is strictly between them. Lean checks the fastest-pair failure and the simultaneous clearance throughout the interval in one theorem, `prime_family_survival`. For \(Q=4\) take \(s=2\cdot3\cdot5\cdot7\cdot11\cdot13=30030\) and \(V=s+5/4\). All 30,030 fastest grids fail, while \((1,30029)\) achieves \(1/30030>1/30032\). For \(V=s+3/2\) the sharper condition is exactly \(30\mid s\). [Lean family theorem](rational_grid_rule.lean) · [Sharp half-integer classification](half-integer-family.md)

## Reproducing the checks

With Python 3.9 or later, run the selector from this directory.

~~~sh
python3 select_rational_grid.py 30 63/2
python3 select_rational_grid.py 5 27/4 --slower-pair
python3 select_rational_grid.py 30030 120125/4
python3 select_rational_grid.py --self-check
~~~

The independent check enumerates the actual pair numerators on 5,616 grids with reduced denominators 2, 4, 6 and 8. The mathematical rule applies at unbounded speeds and runner counts subject to its stated hypotheses.

The Lean sources were checked with Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From a Lake project with this Mathlib, set `src` to the absolute path of this research directory. The following commands build the two local imports in a temporary directory and check the main theorems.

~~~sh
lake env bash -c '
  set -eu
  out=$(mktemp -d)
  export LEAN_PATH="$out:${LEAN_PATH:-}"
  cd "$1"
  lean -o "$out/half_integer_grids.olean" half_integer_grids.lean
  lean -o "$out/rational_star_survival.olean" rational_star_survival.lean
  lean rational_grid_rule.lean
  lean translated_window.lean
' _ "$src"
~~~
