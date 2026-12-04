# Selecting a pair for four integer relative speeds

**Theorem.** For four distinct positive integer speeds, a pair consisting of the fastest speed and one other always supplies a time of clearance at least \(1/5\) on the grid whose denominator is their sum. After removing the common gcd, the two fastest speeds themselves work except for exactly eight tuples. The table gives a different pairwise grid witness for each exception. Denominators are retained to identify the grid.

| Primitive speeds in increasing order | Witness |
| --- | --- |
| 1, 2, 3, 4 | 1/5 |
| 1, 2, 3, 8 | 2/9 |
| 1, 3, 4, 7 | 2/10 |
| 1, 3, 4, 9 | 2/10 |
| 1, 4, 5, 6 | 3/10 |
| 2, 3, 5, 6 | 1/8 |
| 2, 4, 5, 6 | 1/8 |
| 2, 5, 6, 7 | 1/9 |

## Primitive residue triples at clearance 1/5

Take three nonzero residues \(x,y,z\) modulo \(q\ge2\) with \(\gcd(q,x,y,z)=1\). Replace each by its least absolute representative, take its absolute value, and sort the results. A witness is an integer \(a\) such that all three coordinates of \(a(x,y,z)/q\) have distance at least \(1/5\) from an integer. The complete list of triples with no witness is as follows.

| Modulus | Sorted, absolute residue triples without a witness |
| --- | --- |
| 6 | (1, 2, 3) |
| 7 | (1, 2, 3) |
| 8 | (1, 3, 4) |
| 11 | (1, 2, 3), (1, 3, 4), (1, 4, 5), (2, 3, 5), (2, 4, 5) |
| 13 | (1, 3, 4), (2, 5, 6) |
| 16 | (1, 7, 8), (3, 5, 8) |

**A common divisor for two coordinates supplies a witness.** Suppose \(g=\gcd(x,y,q)>1\). Divide \(x,y,q\) by \(g\). Both reduced coordinates are nonzero in the quotient of order \(q/g\). The [two-residue lemma](three-speeds.md) supplies clearance at least \(1/4\) except in its modulus-5 exception. In that exception each nonzero numerator gives clearance at least \(1/5\). Lift a witness for the two reduced coordinates by varying its numerator through the \(g\) values congruent to it modulo \(q/g\). Primitivity ensures \(\gcd(z,g)=1\), so the third coordinate runs over \(g\) equally spaced points on the circle. At least one belongs to the closed interval \([1/5,4/5]\), since the interval has length \(3/5\) and the spacing is at most \(1/2\).

Consequently, for a triple without a witness we have \(\gcd(q,x,y)=\gcd(q,x,z)=\gcd(q,y,z)=1\).

**A large divisor for one coordinate supplies a witness.** Let \(g=\gcd(q,x)\). Since \(x\ne0\) modulo \(q\), its image contains at least two equally spaced points, so we may fix one in the closed middle three fifths. Its numerator fiber consists of \(g\) points. By the preceding pairwise gcd condition, both \(y\) and \(z\) are coprime to \(g\). Each separately sends that fiber to \(g\) equally spaced points, of which at least \(\lfloor3g/5\rfloor\) lie in the closed middle three fifths. If \(g\ge9\), this count exceeds \(g/2\). The inequality follows directly for \(g=9,10\) and from \(3g/5-1>g/2\) for \(g\ge11\). The two sets of good numerators therefore intersect. A triple without a witness must satisfy \(\gcd(q,w)\le8\) for every coordinate \(w\).

**Induction on the modulus.** The [finite verifier](check_composite_grids.py) tested all 21,258,771 primitive sorted triples of nonzero absolute residues modulo every \(q\) from 2 through 256, including repetitions and the half residue at even moduli. It computed the table by intersecting exact integer masks of admissible numerators. Every prime above 256 is covered by the [prime-modulus proof and finite check](four-speed-prime-grids.md).

For composite \(q>256\), suppose a primitive triple fails. Let \(p\) be its least prime divisor and put \(D=q/p\). Then \(D\ge\sqrt q>16\), so every coordinate stays nonzero modulo \(D\) by the gcd bound. The triple remains primitive since \(D\mid q\). Induction gives a witness on the \(D\)-grid, since every exceptional modulus is at most 16. Its time \(a/D\) is also the time \(pa/q\) on the \(q\)-grid, yielding a contradiction.

**Return to speeds.** Write the primitive tuple as \(x<y<z<w\), and take \(q=z+w\). The distances for \(z,w\) agree on this grid. Also \(\gcd(q,x,y,z)=1\) and \(x<y<z<q/2\), so the table applies directly to the first three speeds. The composite rows all have a coordinate equal to half the modulus. The remaining eight entries give exactly the eight exceptions by setting \(w=q-z\). Substituting each listed witness verifies the required distances. For a tuple scaled by an integer \(d\), divide the witness time by \(d\) to place it on the grid for the correspondingly scaled pair.

The proof uses a reproducible finite computation. It establishes a grid selection rule for four integer relative speeds. Its general residue classification and finite computations have not been verified in Lean here.

## Positive real speeds

The pair selection theorem extends to arbitrary distinct positive real speeds. Exactly the positive real rescalings of the eight listed tuples fail on the grid of the two fastest speeds.

Two elementary observations will be used. An irrational rotation \(k\theta\bmod1\), for nonnegative integers \(k\), is equidistributed on the circle, including along any infinite arithmetic progression of indices. This follows by summing the geometric progression for each nonzero Fourier mode and approximating the indicator of an interval from above and below by continuous functions. Second, for \(s\) irrational numbers \(\alpha_i\) and an integer \(L\ge2\), some integer \(d\) with \(1\le d\le L^s\) gives \(0<\|d\alpha_i\|<1/L\) simultaneously. Place the first \(L^s+1\) multiples, starting at zero, into the half-open cubes of side \(1/L\) in \([0,1)^s\) and subtract two in the same cube. Irrationality ensures every coordinate difference is nonzero.

For two positive real speeds \(u,v\), the times \(k/(u+v)\) give equal distances. The fractional parts of \(ku/(u+v)\) are dense or form a finite equally spaced subgroup of order at least 2. Either case supplies a distance at least \(1/3\).

For three distinct positive real speeds \(u<v<w\), consider the grid \(a/(v+w)\). The two independent residues are \(\alpha=u/(v+w)\) and \(\beta=v/(v+w)\). If both are rational, the tuple is a positive real rescaling of an integer tuple and the [three-speed theorem](three-speeds.md) supplies a time, possibly on its alternative pair grid. If exactly one is rational, choose a good numerator class for that coordinate and use density on this class for the irrational coordinate to obtain clearance at least \(1/4\). If both are irrational, choose \(d\) making the two positive distances \(s_1=\|d\alpha\|\) and \(s_2=\|d\beta\|\) less than \(1/6\). At some real time the two speeds \(s_i\) have clearance at least \(1/3\). Round this time to the nearest integer \(j\), losing strictly less than \(1/12\) on each distance. Because \(j\) is an integer, the numerator \(jd\) on the original grid gives the resulting distances. Thus three positive real speeds have a time of clearance at least \(1/4\). Repeated speeds can be handled by extending their set of distinct speeds to three.

Now put \(q=z+w\) for four positive real speeds \(x<y<z<w\) and consider \((\alpha_1,\alpha_2,\alpha_3)=(x,y,z)/q\). The fourth distance equals the third on the \(a/q\) grid.

- If all three coordinates are rational, divide the original speeds by their common real scale to get the primitive integer case.
- With one irrational coordinate, the two rational coordinates have a common good numerator class by the two-residue lemma at threshold \(1/5\), after removing the common gcd of the residues and their denominator. Density on this class supplies the third coordinate.
- With two irrational coordinates, fix a numerator class on which the rational one is good. The irrational coordinates are each in \([1/5,4/5]\bmod1\) with frequency \(3/5\) along that class. By inclusion-exclusion the lower frequency for both to be good is at least \(1/5\), so some numerator works.
- With three irrational coordinates, choose \(d\) making all three speeds \(s_i=\|d\alpha_i\|\) positive and strictly smaller than \(1/10\). They attain clearance at least \(1/4\) at some real time. Rounding that time to the nearest integer \(j\) loses strictly less than \(1/20\), so \(jd\) gives clearance greater than \(1/5\) on the original grid.

All numerator choices may be made nonnegative. Hence every incommensurable tuple works on the grid of the two fastest speeds, and the integer classification describes the commensurable exceptions.
