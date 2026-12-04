# A finite bound for failures of fastest-runner pair grids

**Theorem.** Fix an integer \(m\ge2\). Assume the Lonely Runner Conjecture for \(m-1\) moving integer speeds and a stationary observer. Let \(v_1<\cdots<v_m=V\) be positive integers with greatest common divisor one. Put
\[
 C=\frac{m(m+1)}2,\qquad H=C^{m-1}.
\]
If none of the grids of times \(a/(V+v_j)\), \(1\le j<m\), attains clearance \(1/(m+1)\), then
\[
 V\le H^{m-1}=C^{(m-1)^2}.
\]
Here \(a\) ranges over integers and clearance means \(\min_i\|t v_i\|\), with \(\|x\|\) the distance to the nearest integer. All times can be taken modulo one. In particular, under the lower-dimensional hypothesis, only finitely many primitive tuples of this length can fail on all fastest-runner pair grids.

## When a single grid succeeds

Fix \(j<m\), set \(q=V+v_j\), and suppose every \(v_i\) with \(i<m\) has additive order greater than \(H\) modulo \(q\). That order is \(q/\gcd(q,v_i)\). For \(s=0,\ldots,H\), form the vector of fractional parts of \(s v_i/q\) over all \(i<m\). Partition \([0,1)^{m-1}\) into \(C^{m-1}=H\) half-open cubes of side \(1/C\). Two vectors fall in the same cube. Subtracting the earlier index from the later gives \(1\le h\le H\) and signed integers \(w_i\) with
\[
 w_i\equiv h v_i\pmod q,\qquad 0<|w_i|<q/C\quad(i<m).
\]
The upper bound follows from the difference in each fractional coordinate. The order hypothesis excludes zero in every coordinate.

Apply the lower-dimensional hypothesis to these \(m-1\) integers. Signs preserve distance to the nearest integer. If some absolute values coincide, discard duplicates and pad with distinct positive integer speeds to obtain \(m-1\) speeds. This gives a time \(t\) with \(\|t w_i\|\ge1/m\) for all \(i<m\). Choose an integer \(b\) nearest to \(qt\). Since distance to the nearest integer is 1-Lipschitz,
\[
 \|b w_i/q\|\ge\|t w_i\|-|w_i|/(2q)
   > 1/m-1/(2C)=1/(m+1).
\]
At time \(a/q\) with \(a=bh\bmod q\), each \(v_i\) with \(i<m\) has the same distance as \(b w_i/q\). The omitted speed \(V\) has the same distance as \(v_j\), since \(V\equiv-v_j\pmod q\). Thus this grid succeeds.

## Failure on all fastest-runner grids

For each failed grid, the contrapositive supplies some index \(i=i(j)<m\) with \(d_j=q/\gcd(q,v_i)\le H\). As \(0<v_i<q\), there is an integer \(1\le a_j<d_j\) such that
\[
 d_j v_{i(j)}=a_j(V+v_j).
\]
Make these \(m-1\) equations the rows of an integer matrix \(A\), using the standard coordinate vectors to write row \(j\) as \(d_j e_{i(j)}-a_j e_m-a_j e_j\). Delete the last column of \(A\). Row \(j\) becomes \(d_j e_{i(j)}-a_j e_j\). On the directed graph with one outgoing edge \(j\to i(j)\) at each vertex, let \(\mathcal K\) be the vertex-disjoint directed cycles, including loops. Expanding the determinant by multilinearity, first choose in each row either the term targeting \(i(j)\) or the term targeting \(j\). A choice gives a permutation of the columns exactly when the rows taking the first term form a union of cycles. Relative to taking the diagonal term throughout one cycle of length \(h\), choosing all the alternative terms changes the permutation sign by \((-1)^{h-1}\) and removes \(h\) minus signs from the coefficients. Hence the two cycle contributions have opposite signs. It follows that the absolute determinant is
\[
 \prod_{j\ \mathrm{off\ cycles}}a_j\;
 \prod_{K\in\mathcal K}\left(\prod_{j\in K}d_j-\prod_{j\in K}a_j\right)
 \ \le\ \prod_{j=1}^{m-1}d_j\ \le\ H^{m-1}.
\]
Every factor is positive, so \(A\) has rank \(m-1\). Its signed maximal minors form a nonzero integer kernel vector, by determinant expansion along a duplicate row. This vector is proportional to \(v\), and is an integer multiple of \(v\) by primitivity and Bézout's identity. Its last coordinate therefore has absolute value at least \(V\). The determinant bound proves the theorem.

The proof also applies at \(m=2\), where one moving speed reaches clearance \(1/2\). The argument bounds failures of one restricted choice of grids. A tuple inside the bound can succeed on a fastest-runner grid or on another grid. Checking the full conjecture for that \(m\) still requires dealing with every remaining tuple.

## Pairs containing any designated speed

**Corollary.** Under the same hypothesis, put \(p=m-1\) and \(B=pH^{2p}\). Keeping the same stationary observer, choose any one of the moving relative speeds as \(u\). Then failure on every grid \(u+v_j\) with \(v_j\ne u\) implies
\[
 V\le B(HB)^p .
\]
Consequently, outside this finite bound, each speed belongs to at least one successful pair. The partner and the time may depend on the designated speed.

For \(u=V\) the theorem gives the sharper bound above. Otherwise, use \(u\) as the omitted speed in the single-grid proof. Each failure still implies an edge \(j\to i(j)\) among the other \(p\) indices with
\[
 v_{i(j)}=(a_j/d_j)(u+v_j),\qquad
 1\le d_j\le H,\quad a_j\ge1.
\]
Here the numerator may exceed the denominator. Starting at the index with speed \(V\), follow the directed edges to a cycle \(K\). Before the first repeated index, at most \(p\) steps occur, and each step gives \(v_{i(j)}\ge v_j/H\). Every vertex on this cycle has speed at least \(V/H^p\). Multiplication of the relations around the cycle gives
\[
 R=\prod_{j\in K}\frac{a_j}{d_j}
 =\prod_{j\in K}\frac{v_j}{u+v_j}<1.
\]
The denominator of \(R\) divides \(\prod_{j\in K} d_j\), so \(1-R\ge H^{-p}\). For factors \(0\le x_j\le1\) one has \(1-\prod_j x_j\le\sum_j(1-x_j)\). Consequently
\[
 H^{-p}\le 1-R\le\sum_{j\in K}\frac{u}{u+v_j}
 \le \frac{pH^p u}{V}.
\]
This proves \(V/u\le B\). On every edge, \(a_j=d_j v_{i(j)}/(u+v_j)\le HB\). Use the same maximal minor as above, deleting the column corresponding to \(u\). For every directed cycle its factor is positive by the telescoping product identity, which holds on that cycle irrespective of the sizes of its speeds. Its factor is bounded by \(\prod_{j\in K}d_j\). Each vertex off the cycles contributes \(a_j\le HB\). The minor therefore has absolute value between 1 and \((HB)^p\). The primitive kernel argument gives \(u\le(HB)^p\). Combining this with the ratio bound proves the corollary.

## Real relative speeds

Assume the conjecture for \(m-1\) moving **real** speeds with a stationary observer. A tuple of distinct positive real numbers is *commensurable* if it is a positive real multiple of an integer tuple. For an incommensurable \(m\)-tuple, every designated moving speed \(u\) belongs to some pair \((u,v_j)\) whose grid contains a time of clearance **strictly greater** than \(1/(m+1)\). The grid now means the nonnegative times \(a/(u+v_j)\) for integers \(a\ge0\).

Fix \(q=u+v_j\). For every retained speed, take the additive order of \(v_i/q\) in \(\mathbb R/\mathbb Z\), allowing infinite order. If every such order exceeds \(H\), the same cube argument gives an integer \(1\le h\le H\) and signed real differences \(s_i\equiv h v_i/q\pmod1\) satisfying \(0<|s_i|<1/C\). By the lower-dimensional real hypothesis there is a time \(t\) for these speeds with clearance at least \(1/m\). Signs, repeated magnitudes and padding are handled as in the integer proof. Choose an integer \(b\) nearest to \(t\). The loss in clearance on each coordinate is at most \(|s_i|/2<1/(2C)\), giving strict clearance above the target. Since \(b\) is an integer, \(b s_i\equiv b h v_i/q\pmod1\). Taking \(a=|bh|\) keeps all distances, and the deleted and paired speeds have equal distances on this grid.

If every incident grid fails to give **strict** clearance, each has some retained coordinate of finite order \(d_j\le H\). Positivity gives an integer \(a_j\ge1\) with \(d_j v_{i(j)}=a_j(u+v_j)\), exactly as before. The directed-cycle determinant is nonzero because every cycle satisfies \(\prod a_j/d_j=\prod v_j/(u+v_j)<1\). The resulting integer matrix has a one-dimensional real kernel containing the tuple of speeds. Its signed maximal minors span this same line and are integers. The tuple is therefore commensurable, proving the claim. For a commensurable tuple, rescale to primitive positive integers to apply the preceding bounds.

## Relation to published work

Kravitz gives the unrestricted pair-sum formula for maximum loneliness. Giri and Kravitz and Malikiosis, Santos and Schymura give finite-checking results for the full conjecture. The conclusion above concerns which pairs suffice beyond an explicit bound. It is a written proof and has not been formalized in Lean. [Kravitz, Proposition 2.1](https://escholarship.org/uc/item/3wx931fh) · [Giri and Kravitz, section 1.6](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/structure-of-lonely-runner-spectra/6C8CF8635B7AD8470B1A0104914BA041) · [Malikiosis, Santos and Schymura](https://doi.org/10.1017/fms.2025.10107)
