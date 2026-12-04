# When does a slower-good interval exist?

Fix a stationary observer, one further runner, and a set \(B\) of \(k\ge1\) distinct positive integer slower speeds. Write \(N=k+2\), \(M=\max B\), and \(\|x\|=\min_{z\in\mathbb Z}|x-z|\). The question is whether the set

\[
G(B)=\{t\ge0:\min_{v\in B}\|tv\|\ge 1/N\}
\]

always contains a point. A strict witness gives an interval of positive length by continuity. Both statements remain open here for arbitrary \(k\) and arbitrary \(B\). Fastest-pair failure plays no role in constructing \(G(B)\). Once a slower window exists, the earlier translation theorem applies to an added fastest speed with reduced odd denominator at least three. [Translation theorem](integer_translates.lean)

## A bounded group and one unbounded speed

For every \(2\le k\le49\), suppose some group of \(k-1\) speeds has maximum at most 48 after division by its gcd. The remaining speed may be any positive integer. All \(k\) speeds have clearance strictly above \(1/(k+2)\) throughout some positive-length closed interval.

Here is the proof with the chosen speeds normalized to integers at most 48 and the extra speed \(V\) an integer. The exhaustive verifier proves two statements for each \(k\), using only integer comparisons on rational times.

1. Every selection of at most \(k-1\) bounded speeds has a common time \(t_0\) with clearance at least \(1/k\).
2. For each integer \(1\le V\le 24k\), every such selection has a common time where the bounded speeds and \(V\) all have clearance **strictly greater** than \(1/(k+2)\).

For \(V>24k\), put \(c=1/k\), \(\delta=1/(k+2)\) and \(r=(c-\delta)/48\). At distance less than \(r\) from \(t_0\) each bounded speed still has clearance greater than \(\delta\), since moving time by \(h\) changes a speed's clearance by at most \(48|h|\). As time crosses this open interval, the new phase travels a distance \(2rV>2\delta\). Each closed forbidden band around an integer has width \(2\delta\), so some interior time also strictly clears \(V\). Shrinking around that time gives a positive-length closed interval. The general Lean lemma allows arbitrary real speeds bounded by \(M\) in the core whenever \((c-\delta)V>\delta M\) and \(V\ge M\). In particular, using the reported sharp fourteen-speed bound gives the fifteen-speed result for any fourteen speeds of maximum \(M\) when the fifteenth exceeds \(15M/2\). [Large-speed proof](large_speed_extension.lean) · [Fourteen-speed bound](https://arxiv.org/abs/2609.02604)

If the chosen speeds have a common factor \(g\), rescale time and apply the preceding argument when \(V/g\) is an integer. Otherwise write \(V/g=P/Q\) in lowest terms. Integer translates of the base witness leave all normalized bounded speeds unchanged. Some translate puts the extra speed at distance at least \((Q-1)/(2Q)\ge1/4\). For \(k\ge3\) this exceeds \(1/(k+2)\). At \(k=2\), if the extra phase lands exactly at distance \(1/4\), an arbitrarily small one-sided change strictly improves it while the bounded speed retains its strict slack. Dividing the time interval by \(g\) returns to the original speeds. [Rational phase shift](translated_window.lean)

### How the finite verification works

For each candidate time \(a/q\) form the set of bounded speeds that fail the required inequality. In the test with an extra speed, keep times that strictly clear \(V\). A selection that misses every candidate time must intersect every resulting set. The verifier discards duplicate sets and supersets. It then chooses one unhit set and tries every member as the next speed. Pairwise disjoint unhit sets require separate selections, which bounds the depth remaining. An empty blocked set supplies a witness for every selection. Exhausting the branches rules out all selections of size at most \(k-1\).

The initial grid consists of reduced fractions in \((0,1/2]\) with \(q\le96\). When that grid is inconclusive for an extra speed, the program also tries denominators through \(48+V\). Every reported success uses explicit rational witnesses. No assumption on the denominator of an optimal time enters the proof. At \(k=15\) the initial grid alone verifies the base statement and each \(V=1,\ldots,360\) for all \(\binom{48}{14}=482{,}320{,}623{,}240\) bounded cores. An independent direct intersection of time sets checked all 38,760 fourteen-element subsets of \(1,\ldots,20\) and all 360 values of \(V\). The finite search is a C++ verification. Lean checks the unbounded-speed argument. [Exhaustive verifier](verify_slow_windows.cpp)

A direct union bound using a single distribution of times cannot replace this search even for \(k=15\). Assign weight 2 to speeds 1–12, weight 3 to speeds 13–16, and weight 1 to speeds 17–48. At each time the total weight of speeds with clearance at most \(1/17\) is at least 5 out of 68. This minimum is verified on all 1,096 open cells in \([0,1/2]\) cut out by the threshold crossings. Blocked sets are closed, so at a boundary the blocked weight is at least that of either neighboring cell. Averaging under any distribution of times, some speed has blocking probability at least \(5/68>1/14\). This rules out a proof requiring every speed to have blocking probability below \(1/14\). [Independent exact checks](check_slow_window_search.py)

## A construction for arbitrarily many speeds

For example, if the speeds in \(B\) have distinct exponents of 2 in their prime factorizations, a single time gives clearance **strictly greater than \(1/4\)** for every speed. This yields a positive-length window at the requested threshold for every \(k\ge2\), with no upper bound on the speeds. The odd part of each speed is arbitrary.

More generally, fix integers \(p\ge2\) and \(H\ge0\). Write speeds in groups of the form \(p^n w\) for \(0\le n<H\), with \(\gcd(w,p)=1\). Suppose each group has fewer than \(p\) members. Then all the speeds have strict clearance above \(1/(2p)\) at a common time. To add a group, try the \(p\) possible lifts \((t+j)/p\), \(0\le j<p\). These preserve the previously secured phases for speeds multiplied by \(p\). Each new unit speed sees \(p\) equally spaced phases and excludes at most one lift at distance strictly below \(1/(2p)\). Thus at least one lift works. Starting from an irrational seed avoids equality at every rational boundary. This digit argument is related to prime filtering by Barajas and Serra. [Lean proof](slow_window_lifting.lean) · [Prime Filtering Lemma, section 2](https://kam.mff.cuni.cz/~matousek/cla/barajas-serra-lonelyseven.pdf#page=3)

There is also a rational construction. Set \(D=2pM+1\) and \(q=Dp^H\). Starting from \(1/D\) gives a center \(T=(1+Dj)/q\) with \(0\le j<p^H\). Equality at \(1/(2p)\) would force \(D\mid 2pv\), impossible because \(0<2pv<D\). On this grid the clearance is therefore at least \(1/(2p)+1/(2pq)\). The closed interval of radius \(1/(2pqM)\) about \(T\) clears \(1/(2p)\) throughout. For \(p=2\) and speeds \(1,6,20,56\), the selector returns \(1013/1800\) with clearance \(23/90>1/4\). [Exact selector](find_layer_window.py)

The more general rule chooses a positive integer \(b\). If every group contains \(r\) speeds with \(rb<p\), the construction gives strict clearance above \(b/(2p)\). Indeed an open arc of length \(b/p\) contains at most \(b\) among the \(p\) equally spaced lift phases of one speed. The same rational seed gives a certified radius \(1/(2pqM)\) at this stronger threshold. For instance \(p=5,b=2\) covers \(5,12,13,65\), with two speeds in each of two groups. [Formal digit count and interval](slow_window_lifting.lean)

This also supplies families in which **every rational time of denominator at most \(k+2\) fails**. Take any prime \(p\ge7\), put \(m=(p-1)/2\), and let \(L\) be the least common multiple of \(1,\ldots,p-1,p+1\). Set
\[
 U=\{L\}\cup\{1+ipL:0\le i\le m-2\},\qquad B=U\cup pU.
\]
Both groups have \(m\) speeds with unit parts coprime to \(p\), so two excluded digits per speed give clearance strictly greater than \(1/p\). Here \(k=p-1\), so this exceeds \(1/(k+2)\). Every denominator from 2 through \(p+1\) divides either \(L\) or \(pL\), giving zero clearance on every such grid. For \(p=7\) the speeds are \(1,7,120,840,841,5887\); the selector finds time \(659353/4038531\) with clearance \(82420/576933>1/7\).

The same construction allows an **arbitrary set of \(m\) further speeds divisible by \(p^H\)** at the target \(1/N\) if \(2m<N\) and \(2p\le bN\), with each lower group still satisfying \(rb<p\). For the \(m\) speeds divided by \(p^H\), each forbidden set of times has measure \(2/N\) on the unit circle. Their union has measure less than one, leaving an open interval of strict clearance and hence an irrational starting point. Lifting it through the lower groups preserves those \(m\) phases. The Lean proof supplies the small-core witness using a finite grid. [Theorem core_and_layers](slow_window_lifting.lean)

## Other criteria and the unrestricted question

* If \(p=2k+3\) is prime and divides no speed, there are \(k+1\) nonzero residue classes up to sign, and only \(k\) speeds. Choose an unrepresented class \(\{d,-d\}\) and multiply by \(d^{-1}\) modulo \(p\). The transformed speeds avoid \(0,1,-1\). Time \(d^{-1}/p\), using the least positive inverse, gives clearance at least \(2/p>1/(k+2)\). An interval of length \(1/[p(k+2)M]\) follows. [Prime-grid proof](slow_window_arithmetic.lean)
* If a weak witness exists and the speeds \(u,v\) set the left and right endpoints of its component, a positive component has width at least \(1/[N\operatorname{lcm}(u,v)]\). A singleton requires distinct endpoint speeds satisfying \(N\gcd(u,v)\mid u+v\). Indeed, writing the lap indices as \(a,b\), the width numerator is \(Nuv(R-L)=N[u(b+1)-va]-(u+v)\). These criteria require an initial witness. [Endpoint proof](slow_window_arithmetic.lean)
* For unrestricted speeds at each fixed \(k\le14\), the reported sharp bounds give a witness of clearance \(1/(k+1)\). From that time, the entire right-hand interval of length \(1/[M(k+1)(k+2)]\) clears \(1/(k+2)\). The transfer is kernel-checked here. The sharp bounds come from the cited literature, including computer-assisted preprints. [Transfer proof](slow_window_arithmetic.lean) · [Through ten runners](https://arxiv.org/abs/2511.22427) · [Eleven through thirteen runners](https://arxiv.org/abs/2604.23906) · [Fourteen and fifteen runners](https://arxiv.org/abs/2609.02604)

Let \(\lambda_k=\inf_{|B|=k}\max_t\min_{v\in B}\|tv\|\). Even allowing singleton windows, a general existence proof would give \(1/(k+2)\le\lambda_k\le1/(k+1)\), hence \(k\lambda_k\to1\). The upper bound follows from \(B=\{1,\ldots,k\}\): among the \(k+1\) circle points \(0,t,\ldots,kt\), some gap is at most \(1/(k+1)\). The October 2026 preprint of Hu and Jing gives a general lower bound of \((1+c)/(2k)\) for an absolute positive constant \(c\). Establishing the requested lower bound for every configuration remains the missing step. [Hu and Jing, Theorem 1.1](https://arxiv.org/abs/2610.23790)

## Reproducing the checks

Run these commands in this directory. The C++ verifier exits successfully only when both finite statements hold for its inputs.

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra verify_slow_windows.cpp -o /tmp/verify_slow_windows
for k in $(seq 2 49); do /tmp/verify_slow_windows "$k" 48 || exit 1; done
python3 check_slow_window_search.py
python3 find_layer_window.py 2 1 6 20 56
python3 find_layer_window.py --slots 2 7 1 7 120 840 841 5887
~~~

In a Lean 4.33.1 project with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake env lean` on each of `slow_window_arithmetic.lean`, `slow_window_lifting.lean`, and `large_speed_extension.lean`. The printed axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.
