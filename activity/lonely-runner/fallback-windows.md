# Choosing a slower pair from a good-time interval

Fix an observer and let its distinct positive absolute relative speeds be the finite set \(B\) together with the fastest speed \(V\). The desired clearance is \(\delta\), with \(0<\delta<1/2\). For the usual problem with \(m\) moving relative speeds one takes \(\delta=1/(m+1)\). Write \(F_B(t)=\min_{v\in B}\|vt\|\) for the minimum distance to the nearest integer. Consider a connected component \(J=[l,r]\) of the set of nonnegative times at which \(F_B(t)\ge\delta\). Each component is closed and bounded because any one slower speed has periodically separated closed good intervals and time zero is excluded.

The phases \(p_v(t)=\{vt\}\) stay in \([\delta,1-\delta]\) on \(J\). They are increasing affine functions there. Choose any **left endpoint speed** \(x\in B\) with \(p_x(l)=\delta\) and any **right endpoint speed** \(y\in B\) with \(p_y(r)=1-\delta\). Such speeds exist: otherwise all speeds would allow a common extension to the left or right of the maximal component. The same argument gives both speeds when \(J\) is a singleton.

**Selection rule.** Suppose every grid containing the fastest speed misses clearance \(\delta\). Test \(\|Vl\|\). If it is below \(\delta\), discard the entire component. If it is at least \(\delta\), choose its endpoint speeds \(x,y\). They are distinct, and the numerator and witness time are
\[
 a=xl+yr=\lfloor xl\rfloor+\lfloor yr\rfloor+1,\qquad t=\frac{xl+yr}{x+y}\in[l,r].
\]
In a successful component every time has exactly the same minimum clearance with or without the fastest speed.

**Proof.** In fact it suffices that the grids with denominators \(V+x\) and \(V+y\) miss this particular component. A time in either grid inside \(J\) would itself clear the full set, since the paired phases are negatives modulo one.

Suppose a full witness \(t_0\in J\) exists. Lift the fastest phase to the affine function \(z(t)=Vt-\lfloor Vt_0\rfloor\). Its value at \(t_0\) is in \([\delta,1-\delta]\). Put \(Y_v(t)=1-p_v(t)\). Since \(z\) is increasing,
\[
 z(l)\le 1-\delta=Y_x(l),\qquad z(r)\ge\delta=Y_y(r).
\]
Equality \(z(t)=Y_v(t)\) implies \((V+v)t\in\mathbb Z\), which is excluded for \(v=x,y\). Continuity on \(J\) now yields \(Y_y(t)<z(t)<Y_x(t)\) throughout. In particular \(x\ne y\). Each \(Y_v(t)\) lies in \([F_B(t),1-F_B(t)]\), so \(\|Vt\|>F_B(t)\) at every time in this component. This proves the assertion about the whole clearance profile and the test at its left endpoint.

At \(l\), \(p_x(l)=\delta\le Y_y(l)\). At \(r\), \(p_x(r)\ge\delta=Y_y(r)\). The increasing line \(p_x\) and the decreasing line \(Y_y\) therefore meet in \(J\). Their integer offsets are constant there. Solving for their intersection gives the displayed time, including when the intersection is an endpoint.

**Width certificate.** Under the same fastest-grid failure hypothesis, any component with \(V(r-l)\ge 2\delta\) succeeds. Indeed, a wholly bad component would map under \(t\mapsto Vt\) into a single open interval \((k-\delta,k+\delta)\), since its image is connected. Its width would then satisfy \(V(r-l)<2\delta\). In particular one can choose the endpoint speeds of the widest component whenever it meets the certificate.

For integer relative speeds it suffices to enumerate components in one period \([0,1]\). If they all fail the endpoint test under the fastest-grid hypothesis, there is no lonely time for the given tuple. If a full witness exists, the rule finds a successful slower pair. The unresolved general step would prove that at least one component passes for every admissible tuple at the conjectured threshold. All the component arguments above also hold locally on the half-line for positive real speeds; enumerating one period uses the integer hypothesis.

## Two ways to choose a pair before enumerating components

For integer speeds, suppose the slower maximum is \(d>\delta\) and the largest slower speed is \(M\). Its clearance function is \(M\)-Lipschitz. Around any slower maximizer there is a core-good interval of width at least \(2(d-\delta)/M\). Thus when \(V(d-\delta)\ge M\delta\) and all fastest grids fail, **any pair that attains the slower maximum also attains the full maximum**. The width certificate makes the whole component good, and its full clearance agrees with the slower clearance at the maximizer. In particular, assuming the usual lower-dimensional bound \(d\ge1/m\), the sufficient speed separation is \(V\ge mM\). Without a width or arithmetic certificate, choosing the widest component alone can fail. For slower speeds \(1,4,5,6,7\) and \(V=11\), the widest components are \([22/49,13/28]\) and its reflection. Both fail at threshold \(1/7\).

There is a separate lifting rule when the slower speeds share a factor. Write \(g=\gcd(B)\), \(h=g/\gcd(g,V)\), and take any slower pair that clears \(B\) at time \(t=a/(x+y)\). The shifts \(t+k/g\) all belong to the same pair grid and leave the slower phases fixed. The fastest phases run over \(h\) equally spaced points, one within \(1/(2h)\) of \(1/2\). Therefore the same pair works for the full problem whenever \(\delta\le(h-1)/(2h)\). In particular \(h\ge2\) suffices at the usual threshold when \(m\ge3\).

## Picking a pair by modular arithmetic

Normalize commensurable speeds to primitive positive integers and write \(N=m+1\). For a proposed slower pair \(u,w\), take a divisor \(d\) of \(u+w\) with \(2\le d\le2N\). Every denominator-\(d\) time belongs to the pair grid. If \(d\) divides any speed, discard this divisor. Otherwise:

* For \(d\le N\), choose \(t=1/d\). Every nonzero residue gives clearance at least \(1/d\ge1/N\).
* For \(N<d\le2N\), find an integer \(c\) coprime to \(d\) for which no speed is congruent to \(c\) or \(-c\) modulo \(d\). Choose \(a\equiv c^{-1}\pmod d\). No product \(av\) is congruent to \(0,1,-1\) modulo \(d\), so \(a/d\) gives clearance at least \(2/d\ge1/N\). Reflection gives the same clearance at \((d-a)/d\).

For \(1,4,5,6,7,11\), the pair \(6,7\) has sum 13. The absolute residues of all speeds modulo 13 are \(1,4,5,6,6,2\). The missing class \(c=3\) has inverse 9, so either \(9/13\) or \(4/13\) works. The interval rule independently picks the same pair on \([15/49,13/42]\), where speed 7 enters and speed 6 leaves.

In the [two-largest-speeds survey](two-fastest-survey.md), this modular test alone certified all 22 primitive tuples on which every fastest pair failed. In order of ascending partner ranks 1, 2, 4, 6, the first qualifying rank was used 12, 2, 6, 2 times respectively. A short modular certificate is sufficient in this domain. The interval theorem also applies when no short certificate is available.

## If several speeds have already been ruled out as partners

The endpoint argument works with any group of omitted speeds. Take a full witness and fix the integer phase band occupied by each speed there. In the resulting full interval, any speed attaining an endpoint belongs to a successful pair: pair the left and right endpoint speeds, or pair their common speed with any other speed if they coincide. Therefore if all pairs that touch an omitted speed fail, both extremal bounds are attained by retained speeds. Removing the omitted bands leaves those bounds in place, giving exactly the same interval. This permits the same endpoint choice if both of the two fastest speeds, or a larger group, have failed with every possible partner. [Lean theorem window_of_retained](window_fallback.lean)

The Lean theorem `reflected_phase_bounds` checks the strict reflected-phase inequalities with constant integer offsets for the two endpoint speeds. The same file checks the interval selection and its explicit slower-pair witness. [Lean source](window_fallback.lean)
