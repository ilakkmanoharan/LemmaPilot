# A fastest-pair grid for every integer replacement of a missing nonunit

Let \(N\ge4\), remove a speed \(s\) with \(\gcd(s,N)>1\) from \(\{1,\ldots,N-1\}\), and call the remaining set \(S\). For **every integer fastest speed** \(V>\max S\), there is a partner \(b\in S\) and an integer numerator \(a\ge0\) such that \(t=a/(V+b)\) gives clearance at least \(1/N\) from the stationary observer for every speed in \(S\cup\{V\}\). Combining this with the [coprime-hole construction](missing-unit-core.md) gives the same conclusion for every hole.

The conclusion specifies a pair containing the replacement speed. Zhang classifies the tightness of the unrestricted maximum for one-entry modifications and gives a description of the intervals left by the retained speeds. The interval used below is one side of such a component. [Zhang, sections 1–2](https://arxiv.org/html/2608.13599v3)

On the grid of denominator \(q=V+b\), the speeds \(V,b\) give equal distances. It suffices to check the speeds in \(S\). Because the hole is a nonunit, \(s\ne N-1\) and therefore \(V\ge N\). If the least nonnegative residue \(b=-V\bmod N\) belongs to \(S\), then \(N\mid q\) and \(t=1/N\) works. It remains to treat \(V=kN\) or \(kN-s\).

## A large hole

Suppose \(2s\ge N\). Every retained speed is nonzero modulo \(s\). If \(s\nmid V\), take \(b=-V\bmod s\) in \(\{1,\ldots,s-1\}\). Then \(t=1/s\) belongs to its grid and has the required clearance.

If \(s\mid V\), let \(b\) be the largest retained speed congruent to \(-1\pmod s\). Round \(1/s\) upwards on the \(q\)-grid to \(t=1/s+1/(sq)\). Every speed advances less than \(1/s\). A speed of initial residue at most \(s-2\) stays below \((s-1)/s\). For the initial residue \(s-1\), the largest speed is \(b\), so it suffices that
\[
  (N-s)V\ge sb.
\]
Indeed this is precisely \((s-1)/s+b/(sq)\le1-1/N\). For \(2s=N\) the inequality reduces to \(V\ge b\). For \(2s>N\) we have \(b=s-1\). Write \(V=js\) and \(g=\gcd(N,s)\). Since \(V\) is congruent to \(0\) or \(-s\pmod N\), either \(j\) or \(j+1\) is divisible by \(N/g\). Hence \(j\ge N/g-1\ge N/(N-s)-1\), giving \((N-s)V\ge s^2\).

## A small hole

Suppose \(2s<N\). Set \(c=N-s\), and let \(L\) be the least integer at least \(c\) coprime to \(s\). This lies in \([c,N-1]\), which contains a representative of every residue modulo \(s\). Choose \(p\) with \(pL\equiv-1\pmod s\). All retained speeds have clearance at least \(1/N\) throughout the interval
\[
 t=\frac ps+\delta,\qquad
 \frac1{2Ns}\le\delta\le\frac{c}{NsL}.
\]
To see this, the smallest retained multiple of \(s\) is \(2s\), supplying the lower bound. Every retained speed advances less than \(1/s\) because \(L\ge c\) and its speed is below \(N\). A nonzero initial residue at most \(s-2\) therefore remains in the good region. For the initial residue \(s-1\), the largest relevant speed is \(L\), so the upper bound on \(\delta\) ensures the final residue is at most \(1-1/N\).

On the \(q=V+b\) grid, this interval is reached by choosing an integer \(e\) such that
\[
 q\equiv eL\pmod s,\qquad
 \frac{q}{2N}\le e\le\frac{q c}{NL}.
\]
The numerator is \((pq+e)/s\). We show below that \(L/c\le5/4\), except for \((N,s)=(14,6)\).

First treat \(V=2N-s\). Choose \(e=1\) and \(b=L-V\bmod s\). This residue is nonzero because any common divisor of \(s,N\) also divides \(V\), while \(L\) is a unit modulo \(s\). Thus \(1\le b<s\) and \(3N/2<q<2N\). These inequalities give the grid condition even in the exceptional case, where \(L/c=11/8\).

Otherwise use \(V=kN\) or \(V=kN-s\) and take
\[
 e=\left\lceil\frac{k+1}{2}\right\rceil,\qquad
 b\in[c,N-1],\quad b\equiv eL-V\pmod s .
\]
Since \(c>s\) this partner is retained. We have \(q<(k+1)N\), giving the lower bound for \(e\). To obtain the upper bound, it suffices that \(q\ge Ne(L/c)\).

- If \(k\ge3\), then \(q\ge kN\) since \(b\ge c>s\), and \(5e/4\le k\).
- If \(k=1\), only \(V=N\) is possible and \(q\ge N+c>3N/2\), with \(e=1\).
- If \(k=2\), the case left is \(V=2N\). Here \(q\ge2N+c>5N/2\) and \(e=2\).

For \((N,s)=(14,6)\), \(c=8,L=11\). The preceding proof for \(k=1\) still works. For \(V=28\) the indicated partner is \(b=12\), giving \(q=40\ge2\cdot14\cdot11/8\). For \(k=3,4\) use \(q\ge14k+2\), respectively at least 44 and 58, with \(e=2,3\). For \(k\ge5\) the bound \(e\le7k/10\) gives \(11e/8<k\).

**The coprime-gap estimate.** The classical Jacobsthal bound \(j(s)\le2^{\omega(s)}\), where \(\omega(s)\) counts distinct prime divisors, gives \(L-c\le2^{\omega(s)}-1\). For \(h=\omega(s)\ge3\), \(s\ge4(2^h-1)\). The case \(h=3\) follows from \(2\cdot3\cdot5=30\); each extra distinct prime multiplies the minimum by at least 3. Since \(c>s\), the desired \(L-c\le c/4\) follows. It also follows for \(h=2,s\ge12\) and \(h=1,s\ge4\). For \(s=2,3\), divisibility of \(N\) by \(s\) and \(2s<N\) give \(c\ge2s\). For \(s=10\) we have \(c\ge12\) since \(N=21\) is coprime to 10; hence the gap bound 3 suffices. For \(s=6\), the same argument works when \(c\ge12\). The remaining eligible values are \(N=14,15,16\), with \(L=11\) in each case. Only 14 exceeds the ratio \(5/4\). [Jacobsthal estimate used in Zhang, Corollary 2.10](https://arxiv.org/html/2608.13599v3)

## Other real fastest speeds

For irrational \(V\), **every** pair \((V,b)\) gives strict clearance. When \(2s\ge N\), a neighborhood of \(1/s\) is strictly good for the core. When \(2s<N\), the interior of the displayed interval is strictly good and nonempty because \(L<2c\). For each partner, the multiples of \(1/(V+b)\) are dense modulo one and meet that open interval.

For a noninteger rational \(V=P/Q\) in lowest terms, the slower pair \((1,N-1)\) always supplies a full witness. Both speeds occur because the missing speed is a nonunit. At times \(1/N+k\), the slower phases are unchanged and good, while the fastest phase runs over \(Q\ge2\) equally spaced points. At least one lies in \([1/N,1-1/N]\) because this interval has length at least \(1/2\). Every such time is on the pair grid of denominator \(N\). If all the fastest-pair grids fail, the [endpoint argument](fallback-windows.md) shows that the entire slower good-time component containing this witness survives the addition of \(V\).

For the fastest-pair question, normalized times \(Qk/(P+Qb)\) visit the full denominator-\((P+Qb)\) grid modulo one. Thus any positive-length closed good core interval of length \(w\) certifies every partner with \(P+Qb\ge1/w\). For \(2s<N\) one may take \(w=(2c-L)/(2NsL)\). This gives a finite remainder for testing rational fastest-pair failures at each fixed \(N,s\).

In the small example \(N=6,s=2,V=11/2\), all four fastest pairs fail. Multiplication by 2 gives the integer tuple \((2,6,8,10,11)\), on which an exact numerator check finds no successful grid incident to 11. In the original speeds the slower pair \((1,5)\) works at \(5/6\).

## An infinite family requiring a slower pair

For the replacement \(V=s+3/2\) with \(N=s+2\) and \(s\ge3\), every fastest-pair grid fails exactly at the multiples of 30. The slower pair \((1,s-1)\) nevertheless gives strict clearance at \(1/s\). [Classification, surviving interval and proof](half-integer-family.md)

The [witness constructor](check_nonunit_hole.py) uses the formulas in the integer proof. Direct residue checks verified all 1,434,283 constructions for \(4\le N\le100\), nonunit holes and \(N\le V\le12N\). The general argument is a written proof without a Lean certificate.
