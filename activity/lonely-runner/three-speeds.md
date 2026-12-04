# Selecting a pair for three integer relative speeds

Let \(0<u<v<w\) be integer speeds with \(\gcd(u,v,w)=1\). For a positive integer \(q\), the grid with denominator \(q\) contains every time \(a/q\), including unreduced fractions. The clearance at a time \(t\) is the minimum of \(\|ut\|,\|vt\|,\|wt\|\), where \(\|s\|\) is the distance to the nearest integer.

**Pair selection theorem.** The grid with denominator \(v+w\) gives clearance at least \(1/4\) for every such triple except \((1,2,3)\). For that triple, \(u+w=4\) works at \(t=1/4\). The grid with denominator \(u+w\) works except for exactly \((1,2,4)\) and \((1,3,4)\). The first is rescued at \(t=1/3\) on the denominator-6 grid and the second at \(t=3/7\) on the denominator-7 grid. Common integer factors can be removed by rescaling time.

## A cyclic group lemma

Suppose \(q\ge2\), \(x,y\ne0\bmod q\), and \(\gcd(x,y,q)=1\). Some integer \(a\) has both least nonnegative residues \(ax,ay\bmod q\) in the closed interval \([q/4,3q/4]\), with exactly one type of exception. It occurs at \(q=5\) when \(y\equiv\pm2x\pmod 5\).

**Proof.** First suppose \(g=\gcd(x,q)>1\). The image of multiplication by \(x\) has order \(q/g\ge2\) and consists of equally spaced points around the circle. It meets the closed middle half. Fix a numerator \(a_0\) mapping into that half. All numerators in its fiber have the form \(a_0+jq/g\) modulo \(q\). Since \(\gcd(y,g)=1\), multiplication by \(y\) maps the fiber to \(g\) equally spaced points. This set also meets the closed middle half. The same argument applies if \(y\) is a nonunit.

For two units, multiply the numerator by \(x\) and put \(b=yx^{-1}\bmod q\). Let \(I\) be the residues in the closed middle half. We seek a point of \(I\cap b^{-1}I\). Both sets exclude zero and have the same cardinality. If \(q\) is congruent to 0, 2 or 3 modulo 4, then \(2|I|>q-1\), so they intersect.

Write \(q=4k+1\) for the remaining case. Here \(I=\{k+1,\ldots,3k\}\) and the other nonzero residues form \(J=\{\pm1,\ldots,\pm k\}\). Both sets have size \(2k\). If the intersection is empty, multiplication by \(b\) interchanges \(I\) and \(J\). In particular \(b\in I\). By changing its sign we may choose \(k+1\le b\le2k\). If \(k\ge2\), then \(2\in J\), so \(2b\in I\). As \(2b<q\), this forces \(b\le3k/2\). If \(k\ge3\), then also \(3\in J\), but \(3k<3b\le9k/2\). Either \(3b<q\) and it is above \(I\), or subtracting \(q\) puts it below \(k+1\). This contradicts \(3b\in I\). If \(k=2\), the bounds force \(b=3\), a nonunit modulo 9. Finally, for \(k=1\) the sets are \(\{\pm1\}\) and \(\{\pm2\}\) modulo 5. They are interchanged exactly by multiplication by \(\pm2\). This proves the lemma.

On a pairwise grid the two speeds of the pair give opposite residues and hence identical distances. For \(q=v+w\) apply the lemma with \((x,y)=(u,v)\). For \(q=u+w\) use the same residues. Each modulus exceeds every speed, and in either case \(\gcd(u,v,q)=1\). The only ordered triple with \(v+w=5\) is \((1,2,3)\). The only triples with \(u+w=5\) are \((1,2,4)\) and \((1,3,4)\). Their two residues meet the exceptional ratio condition. This gives the stated selection rule.

## Independent finite check

An exhaustive integer check for \(2\le q\le250\) tested 2,167,504 triples \((q,x,y)\) with \(1\le x\le y<q\) and \(\gcd(x,y,q)=1\). For each \(x\) it formed a bit mask of numerators satisfying \(q\le4(ax\bmod q)\le3q\), then intersected the masks for \(x\) and \(y\). The only empty intersections occurred at \(q=5\) for \((x,y)=(1,2),(1,3),(2,4),(3,4)\). The argument above covers all moduli. This is a mathematical proof of a restricted grid result, with no Lean verification of the full lemma claimed here.
