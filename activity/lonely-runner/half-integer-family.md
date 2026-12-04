# A surviving interval when every fastest pair fails

Fix an integer \(s\ge3\). Use a stationary observer, the slower speeds
\[
 B=\{1,2,\ldots,s-1,s+1\},
\]
and the fastest speed \(V=s+3/2\). There are \(N=s+2\) runners including the observer.

**Theorem.** Every pair containing \(V\) fails at threshold \(1/N\) **exactly when \(30\mid s\)**. In all cases the slower pair \(1,s-1\) supplies the time \(1/s\), with clearance exactly \(1/s>1/N\). In fact the whole slower-runner window
\[
 \left[\frac{s+3}{(s+1)(s+2)},\ \frac{s+1}{(s-1)(s+2)}\right]
\]
survives. It has positive length. The endpoints are set by \(s+1\) entering its allowed band and \(s-1\) leaving its band. Lean checked both directions of the fastest-pair classification for every integer \(s\ge3\). It also checked that the closed interval clears every speed and contains the slower-pair time strictly between its endpoints. [Lean classification](half_integer_grids.lean) · [Lean interval proof](rational_star_survival.lean)

At \(1/s\) all smaller integer speeds have nonzero residues modulo \(s\), including \(s+1\). Speed 1 attains the minimum \(1/s\). The fastest speed has distance \(3/(2s)\) since \(s\ge3\). This proves the strict time witness directly.

## Why every fastest pair fails for multiples of 30

Suppose \(30\mid s\). For any \(b\in B\), times on the fastest-pair grid have the form \(2k/q\), where \(q=2s+3+2b\) is odd and \(q\le4s+5\). On this grid \(V\) has the same clearance as \(b\), so it suffices to rule out a time clearing \(B\). Write any proposed time in lowest terms as \(a/d\) modulo one. Then \(d\mid q\). If \(d<N\), the speed \(d\) is retained since \(d\) is odd and the missing speed \(s\) is even. That speed has clearance zero. Thus \(d\ge N\).

Place the \(N\) distinct points \(ja\bmod d\), \(j=0,\ldots,N-1\), in circular order and measure their gaps in integer residue units. Put \(h=\lceil d/N\rceil\le4\). A gap smaller than \(h\) would violate the clearance requirement for the absolute difference of its endpoint indices, unless that difference equals the missing speed \(s\). At most two unordered pairs of indices have that difference, namely \((0,s)\) and \((1,s+1)\).

At least one gap is short, since \(d\) is odd, \(N\) is even, and \(Nh>d\). Every short gap has the same length \(r=\min(as\bmod d,-as\bmod d)\), with \(1\le r<h\): its length is less than \(d/N\), hence less than half the circle. All remaining gaps have length at least \(h\). Adding them gives
\[
 d\ge (N-2)h+2r=sh+2r.
\]
Set \(e=d-sh\). This odd integer is at least \(2r\) and is strictly below \(2h\). For \(h\le3\) it is at most 5. For \(h=4\), the bound \(d\le4s+5\) also gives \(e\le5\). Thus \(e=3\) or \(5\). Both divide \(s\), so \(e\mid d\) and \(e\mid r\). This contradicts \(0<2r\le e\).

## A successful fastest pair for every other parameter

For odd \(s\ge5\), take \(b=(s+3)/2\) and \(t=2/N\). Every core speed has nonzero residue after multiplication by 2 modulo odd \(N\). The identity \((V+b)t=3\) puts the time on the required grid.

Suppose \(s\ge8\) is even and \(30\nmid s\). Choose the row whose \(w\) is coprime to \(s\), using the first one if both are available.

| Condition | \(w\) | Partner \(b\) | \(q=2s+3+2b\) |
| --- | ---: | ---: | ---: |
| \(3\nmid s\) | 3 | \(s/2\) | \(3s+3\) |
| \(5\nmid s\) | 5 | \(s+1\) | \(4s+5\) |

In either row \(q\equiv w\bmod s\) and \(Nw\le2q\). Choose \(p\) with \(pw\equiv-1\bmod s\). The rational number
\[
 t_0=\frac{pq+1}{sq}=\frac p s+\frac1{sq}
\]
is a denominator-\(q\) grid time. At \(p/s\), all retained residues are nonzero. The only retained speed at residue \(s-1\) is \(w\): residue 1 is the only repeated speed class in \(B\), and \(1<w<s\). A retained speed \(v\) at any lower residue advances by \(v/(sq)<1/s\) and stays in the allowed band. For \(w\), the final distance from the next integer is \(1/s-w/(sq)\ge1/N\) by \(Nw\le2q\). Thus the core clears. Since \(q\) is odd, there exists \(k\ge0\) with \(2k\equiv(pq+1)/s\bmod q\). At the actual pair time \(2k/q\), the integer core phases are unchanged and the fastest speed copies \(b\).

For the remaining \(s=3,4,6\), direct choices \((b,t)\) are respectively \((1,4/11),(2,4/15),(4,4/23)\). This exhausts all \(s\ge3\).

For example, \(s=30\) gives 32 runners. All 30 fastest-pair grids fail and the slower pair \(1,29\) gives \(t=1/30\), strictly above the required clearance \(1/32\). [Exact finite replay](check_half_integer_family.py)

For other rational fastest speeds, a prime-factor test decides individual odd-denominator grids. It gives examples with every even reduced denominator. [General partner rule](rational-grid-rule.md)
