# Pair selection for an arithmetic progression of relative speeds

Fix one reference runner. For any integer \(m\ge2\), suppose the other runners have positive absolute relative speeds
\[
s,2s,\ldots,(m-1)s,\ V,\qquad s>0,\quad V>0.
\]
Some pair containing the exceptional speed \(V\) supplies a time of clearance at least \(1/(m+1)\). The exceptional speed can be smaller or larger than any of the others. If \(V/s\) is irrational, every pair joining \(V\) to one of the progression speeds supplies a time of strictly greater clearance.

Write \(\lambda=V/s\) and select an index \(u\) from 1 through \(m-1\). At physical time \(a/(V+us)\), the normalized time is \(\tau=a/(\lambda+u)\). The phases of speeds \(V\) and \(us\) sum to the integer \(a\), so their distances to the reference runner agree. Every progression speed clears whenever the fractional part of \(\tau\) is in
\[
 I=\left[\frac1{m+1},\frac1m\right].
\]
Indeed, for \(t\in I\) and \(1\le j<m\), the phase \(jt\) lies between \(1/(m+1)\) and \((m-1)/m\). The interior gives strict clearance.

If \(\lambda\) is irrational, the nonnegative multiples of \(1/(\lambda+u)\) are dense modulo one. For every \(u\), some numerator hits the interior of \(I\).

Suppose \(\lambda=P/Q\) in lowest terms. For \(q=P+Qu\), the normalized times \(Qa/q\) run through the full denominator-\(q\) grid modulo one because \(\gcd(Q,q)=1\). We construct \(u\) and a residue \(r=q\bmod m\) satisfying \(q\ge(m+1)r\). Then the integer \(b=(q-r)/m\) satisfies \(1/(m+1)\le b/q\le1/m\), so any nonnegative \(a\) with \(Qa\equiv b\pmod q\) works.

* If \(\gcd(Q,m)=1\) and \(m\nmid P\), choose \(u\equiv-PQ^{-1}\pmod m\) in \(1,\ldots,m-1\). This gives \(r=0\).
* If \(\gcd(Q,m)=1\) and \(m\mid P\), choose \(u\equiv Q^{-1}\pmod m\) in the same range. Now \(r=1\) and \(q\ge m+1\).
* If \(g=\gcd(Q,m)>1\), set \(r=P\bmod g\). The congruence \(P+Qu\equiv r\pmod m\) fixes one residue class modulo \(m/g\). Choose its representative in \([m-m/g,m-1]\). Then \(Qu\ge g(m-m/g)=m(g-1)\ge mr\), and \(P\ge r\).

In the integer case \(Q=1\), the rule has a short form. Pair \(V\) with the core index complementary to \(P\) modulo \(m\) when \(m\nmid P\). When \(P=km\), pair it with index 1 and use normalized time \(k/(km+1)\).
