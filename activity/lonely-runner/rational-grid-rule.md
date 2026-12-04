# Which partner works for a rational fastest speed?

Use a stationary observer, an integer \(s\ge3\), and slower speeds \(B=\{1,\ldots,s-1,s+1\}\). The target is \(1/(s+2)\). Let the fastest speed be a reduced fraction \(V=P/Q>s+1\), with \(Q>0\). For a proposed partner \(b\in B\), put \(q=P+Qb\).

**Exact rule for every denominator.** Write \(N=s+2\). The pair \((V,b)\) works if either \(s\mid q\) or \(N\mid q\). Otherwise list all positive \(x\equiv q\pmod s\) with \(Nx\le2q\). The pair works exactly when at least one listed integer has a prime factor \(p\le s+1\) that does not divide \(s\). The rule includes odd and even \(s,Q,q\), including integer fastest speeds. [Lean proof](rational_grid_rule.lean)

**Constructing the numerator.** In the divisibility cases take \(A=q/s\) or \(A=q/N\) respectively. For a qualifying \(x,p\), set \(e=x/p\) and take the least nonnegative \(j\equiv-p^{-1}\pmod s\). Then \(A=(jq+e)/s\) is integral. Choose \(k\equiv A Q^{-1}\pmod q\), with \(0\le k<q\). The time \(Qk/q\) has the same phases as \(A/q\) on the integer speeds, and \((V+b)Qk/q=k\) makes the fastest runner copy its partner’s distance. The selector uses an equivalent search over invertible residues. Each returned witness is checked against every speed. [Exact selector](select_rational_grid.py)

## Which slower pair to pick

For every reduced **noninteger** fastest speed \(V=P/Q>s+1\), pick the pair \((1,s-1)\). At \(T_0=1/s\), all slower speeds clear \(1/s\). At each \(T_k=1/s+k\) they have exactly the same phases. For \(0\le k<Q\), the fastest phases form a rotated set of \(Q\) equally spaced points. Pick the one nearest half a lap. It lies within \(1/(2Q)\) of the half lap, so its distance from the observer is at least \((Q-1)/(2Q)\). For every odd \(Q\ge3\) this is at least \(1/3\ge1/s\). No upper bound on \(V\) is needed.

One modular inverse gives the shift without scanning the translates. Choose a nearest integer \(n\) to \(Q/2-P/s\), then take \(k=nP^{-1}\bmod Q\) in \(\{0,\ldots,Q-1\}\). The pair’s speed sum is \(s\), so \(T_k\) belongs to its grid. Speed 1 attains the clearance \(1/s\). All speeds are at most \(V\), hence the entire closed interval centered at \(T_k\) with radius
\[
\varepsilon=\frac{1/s-1/(s+2)}{V}>0
\]
clears the target. For \(Q=2\) the same argument gives at least \(1/4\). The only extra case, \(s=3\), has fastest phases on the sixths of the circle, where distance at least \(1/4\) implies distance at least \(1/3\). The earlier two-time rule for even denominators also remains available. [Lean proof for every reduced denominator at least two](translated_window.lean)

For example, with \(s=4\) and \(V=25/3\), the fastest runner has clearance only \(1/12\) at \(1/4\). Shifting to \(5/4\) gives full clearance \(1/4\). The closed interval \([31/25,63/50]\) clears the target \(1/6\).

### Transferring any slower window

The phase argument works for **any finite nonempty set of positive integer slower speeds**. Start with any nonempty closed window \(J\) where all slower speeds clear \(\delta\). Choose \(t_0\in J\). If \(\delta\le(Q-1)/(2Q)\), some integer translate \(J+k\), \(0\le k<Q\), contains a full witness at \(t_0+k\). The translated slower bands are exactly the original ones shifted in time. If all fastest-pair grids fail, the endpoint theorem makes **every time in this particular translate** a full witness. The translate has the same length as \(J\). This applies to odd \(Q\ge3\) at the usual threshold for at least three runners. Finding a nonempty slower window is still a hypothesis for arbitrary speeds. [Lean translation theorem](integer_translates.lean) · [Endpoint theorem](window_fallback.lean)

## Why the test is exact

If \(s\mid q\) or \(N\mid q\), the respective normalized grid times \(1/s\) and \(1/N\) already clear the integer core. Assume neither divides \(q\), and suppose the core clears at \(A/q\). Among the \(N\) points \(jA/q\) for \(0\le j<N\), two lie at circular distance strictly below \(1/N\). Otherwise the circular gaps are all \(1/N\), which would force \(N\) to divide \(q\). The difference of their indices must be the omitted speed \(s\), since every other index difference is retained. After reflection if needed there is an integer \(j\) with
\[
e=sA-qj\ge0,\qquad Ne<q.
\]
The integers \(j,s\) are coprime. A common factor \(g>1\) would make the retained speed \(s/g\) fail at the same time. Also \(e\ne0\), since otherwise \(s\mid q\).

Choose \(w\in[2,s+1]\) with \(jw\equiv-1\pmod s\). In passing from \(j/s\) to \(A/q=j/s+e/(sq)\), speed \(w\) advances toward its next integer by \(ew/(sq)<1/s\). Its remaining distance must be at least \(1/N\), so \(New\le2q\). The identity \(e=sA-qj\) gives \(ew\equiv q\pmod s\). Thus \(x=ew\) is in the list, and any prime factor of the unit \(w\ge2\) meets the test. [Lean necessity proof](half_integer_grids.lean)

Conversely, let \(x=ep\) meet the prime-factor test. For \(p\ge3\), the inequality \(Ne<q\) follows from \(Nep\le2q\), while for \(p=2\) equality would give \(q=Ne\) and hence \(N\mid q\). At \(j/s\) every retained speed has a nonzero residue. During the shift to \(A/q\), every speed advances less than \(1/s\). Speeds starting at residues \(1,\ldots,s-2\) remain in the allowed band. A speed starting at residue \(s-1\) is congruent to \(p\pmod s\) and is at most \(p\), since the next representative \(p+s\) exceeds the largest retained speed. For those speeds \(Nep\le2q\) gives precisely the needed clearance at the upper end. This constructs the witness and proves sufficiency.

## An infinite family for every even denominator

Fix any even \(Q\ge2\). Take \(s\) to be any positive multiple of the product of the primes below \(4Q\). For every reduced fraction \(s+1<P/Q<s+2\), and every partner \(b\), we have \(q<2Q(s+2)\). Thus every listed \(x\) is strictly smaller than \(4Q\), and all of its prime factors divide \(s\). **Every fastest-pair grid fails.**

Nevertheless the slower pair \((1,s-1)\) supplies \(t=1/s\). The entire closed interval
\[
\left[\frac{s+3}{(s+1)(s+2)},\ \frac{s+1}{(s-1)(s+2)}\right]
\]
survives. Its endpoints come from speeds \(s+1\) and \(s-1\), and \(1/s\) is strictly between them. Lean checks the fastest-pair failure and the simultaneous clearance throughout the interval in one theorem, `prime_family_survival`. For \(Q=4\) take \(s=2\cdot3\cdot5\cdot7\cdot11\cdot13=30030\) and \(V=s+5/4\). All 30,030 fastest grids fail, while \((1,30029)\) achieves \(1/30030>1/30032\). For \(V=s+3/2\) the sharper condition is exactly \(30\mid s\). [Lean family theorem](rational_grid_rule.lean) · [Sharp half-integer classification](half-integer-family.md)

## Genuine failures for every odd denominator greater than one

Fix odd \(Q\ge3\). Let \(s\) be a positive multiple of \(Q\) and every prime below \(4Q+2\). Set \(N=s+2\) and \(P=(Q+1)N\). Then \(P/Q>s+1\) is reduced because \(\gcd(Q,N)=\gcd(Q,2)=1\). For any retained \(b\), put \(q=P+Qb\). Since \(q\equiv2\pmod Q\) and \(Q\mid s\), we have \(s\nmid q\). Since \(0<b<N\) and \(\gcd(Q,N)=1\), we also have \(N\nmid q\). Finally \(q<(2Q+1)N\), so every candidate product \(x\) in the partner test is smaller than \(4Q+2\). Every prime factor of \(x\) divides \(s\). Consequently **all fastest-pair grids fail**, and the slower-pair construction above still produces a positive-length interval. There are infinitely many such \(s\) for each fixed \(Q\). [Lean family proof](rational_grid_rule.lean)

A smaller example uses \(s=330,\ V=1328/3\). Here \(x<14\) and \(x\equiv2\pmod3\), leaving \(2,5,8,11\). Their prime factors divide 330. **All 330 fastest partners fail.** At \(t=1/330\), the fastest clearance is \(169/495\), and the slower pair \((1,329)\) attains \(1/330>1/332\). [Lean example](rational_grid_rule.lean) · [Independent numerator enumeration](select_rational_grid.py)

## The integer boundary

For \(Q=1\), integer shifts preserve the fastest phase as well. If \(s\nmid V\), the time \(1/s\) achieves strict clearance. If \(V=ms\), a positive-length interval exists exactly when some \(w\) with \(2\le w<2m\) is coprime to \(s\). The smallest unit greater than one is at most \(s-1\), since \(s-1\) is itself a unit. Lean checks the full equivalence in `integer_window_iff`. For multiples this is the single-entry acceleration criterion of Goddyn and Wong with \(N=s+2\) and deleted speed \(s\). Strict clearance gives a positive interval by continuity. Conversely a positive interval contains a point off all threshold equalities, since a finite set of nonzero integer speeds has only finitely many such times per period. [Lean interval classification](integer_replacement.lean) · [Goddyn–Wong criterion and Zhang’s classification, Section 1.3](https://arxiv.org/html/2608.13599v3#S1.SS3)

For a qualifying \(2\le w\le s+1\), let \(a\equiv-w^{-1}\pmod s\) and \(q=(s+2)m-1\). The time \(a/s+1/(sq)\) has strict clearance, giving an explicit interval. For \(s=6, V=12\), all \(w=2,3\) share a factor with 6. The only full witnesses modulo one are \(1/8,3/8,5/8,7/8\). Thus no positive-length interval exists in this integer example. Its fastest pair \((12,4)\) does work at \(1/8\). [Lean necessity and explicit integer witness](integer_replacement.lean) · [Lean classification of the four times](integer_boundary.lean)

## Reproducing the checks

With Python 3.9 or later, run the selector from this directory.

~~~sh
python3 select_rational_grid.py 330 1328/3
python3 select_rational_grid.py 4 25/3 --interval
python3 select_rational_grid.py 6 12 --interval
python3 select_rational_grid.py 30 63/2
python3 select_rational_grid.py 5 27/4 --slower-pair
python3 select_rational_grid.py 30030 120125/4
python3 select_rational_grid.py --self-check
~~~

The independent check enumerates the actual pair numerators on 33,852 individual grids with reduced denominators from 1 through 9 and sizes from 3 through 28. It also checks each of the 330 grids at 1328/3 directly and compares the selected translate against all shifts in the small noninteger cases. Independent intersections of the exact lap bands agreed with the positive-interval classification on 154 integer replacements. The mathematical rule applies at unbounded speeds and runner counts subject to its stated hypotheses.

The Lean sources were checked with Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From a Lake project with this Mathlib, set `src` to the absolute path of this research directory. The following commands build the local imports in a temporary directory and check the main theorems.

~~~sh
lake env bash -c '
  set -eu
  out=$(mktemp -d)
  export LEAN_PATH="$out:${LEAN_PATH:-}"
  cd "$1"
  lean -o "$out/half_integer_grids.olean" half_integer_grids.lean
  lean -o "$out/rational_star_survival.olean" rational_star_survival.lean
  lean rational_grid_rule.lean
  lean -o "$out/translated_window.olean" translated_window.lean
  lean -o "$out/window_fallback.olean" window_fallback.lean
  lean integer_translates.lean
  lean integer_boundary.lean
  lean integer_replacement.lean
' _ "$src"
~~~
