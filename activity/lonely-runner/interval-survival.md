# When does a slower-runner interval survive?

Fix an observer, a fastest relative speed \(V\), and a nonempty finite set \(B\) of slower positive relative speeds. Write \(N=|B|+2\) for the total number of runners, \(\delta=1/N\), and \(\|x\|\) for distance to the nearest integer. A slow-good window is a connected component of the times at which every member of \(B\) clears \(\delta\). A singleton counts. A window survives if every time in it also clears \(V\).

For an explicit infinite family where all fastest pairs fail, take \(s=30,60,90,\ldots\), slower speeds \(1,\ldots,s-1,s+1\), and fastest speed \(s+3/2\). A positive-length interval around \(1/s\) survives for every \(s\) in this family. Lean verified the exact fastest-pair classification as \(s\) ranges over every integer at least 3. [Surviving family](half-integer-family.md) · [Lean classification](half_integer_grids.lean)

More generally, fix any even denominator \(Q\). If every prime below \(4Q\) divides \(s\), every reduced fastest speed \(P/Q\) strictly between \(s+1\) and \(s+2\) makes all fastest grids fail. The same explicit interval survives throughout the band. At \(Q=4\) one can take \(s=30030\), giving 30,030 failing fastest-pair grids. [General family and fixed-partner test](rational-grid-rule.md)

For any positive integer slower speeds, start with a nonempty slower-good window. An integer shift preserves every slower phase. For a reduced added speed \(P/Q\), some shift puts a chosen point of that window at fastest clearance at least \((Q-1)/(2Q)\). When this reaches the target and all fastest pairs fail, the **entire translated window** survives. At the usual threshold this includes every odd \(Q\ge3\) for at least three runners. In the one-hole family there is an explicit slower window, yielding unconditional positive-length survival for all noninteger rational fastest speeds. [Translation proof](integer_translates.lean) · [Construction and odd-denominator examples](rational-grid-rule.md)

The starting window exists for any number of positive integer speeds with distinct exponents of 2, and for any set of at least two speeds with all but one in a common dilation of the integers 1 through 48. The second statement combines a finite search with a large-speed estimate. [Slower-window existence proofs](slower-window-existence.md)

## What a universal survival proof would settle

For each configuration the following statements are equivalent.

1. Some nonnegative time clears every speed.
2. If all grids of the form \(a/(V+u)\), \(u\in B\), miss the target, some nonempty slow-good window survives.

For \(1\Rightarrow2\), take a full witness and fix the lap of each runner at that time. The interval bounded by those slow laps is entirely good for the fastest runner by the [endpoint theorem](fallback-windows.md). For \(2\Rightarrow1\), a successful fastest grid already gives a full witness. If all those grids fail, choose a time in the surviving window. Nonemptiness is essential in this implication. The Lean statement uses closed lap bands and nonnegative times, and checks both implications. [Formal equivalence](window_fallback.lean)

Quantifying this equivalence over all speed sets leaves the full existence problem open. Fixing an observer subtracts its speed from every other speed. Taking absolute values preserves distances, and repeated magnitudes can be discarded using the stronger threshold for the smaller set. Proving the integer-speed cases in every dimension suffices for the real-speed statement by the rational reduction. [Bohman, Holzman and Kleitman, Section 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v8i2r3/pdf/#page=12)

## Ways to force a witness

**Separation of two times.** Let \(t_1,t_2\) both clear the slower speeds. If \(\|V(t_1-t_2)\|\ge2\delta\), one of these exact times clears the full tuple. Indeed, if both fastest phases were within strict distance \(\delta\) of integers, their difference would be within strict distance \(2\delta\) of an integer. Under fastest-grid failure the entire slow window containing the successful time survives. [Lean proof](pair_separation.lean)

For \(1,4,5,6,7,11\), take \(t_1=15/49\) and \(t_2=5/14\). All five slower speeds clear \(1/7\) at both endpoints, and \(\|11(t_1-t_2)\|=43/98>2/7\). The first time works for the full set. An exact replay using endpoints certifies all 22 primitive fastest-grid failures in the [two-unbounded-speeds survey](two-fastest-survey.md). The previous single-window width test certifies five. Pipe the verbose output of the C++ survey with arguments \(\,20\ 3\ 22\ \texttt{show_failures}\,\) into the Python replayer to reproduce the counts. [Endpoint replayer](check_endpoint_separation.py)

Choosing a time that maximizes the slower runners’ clearance can discard every witness. For the same speeds \(1,4,5,6,7,11\), the slower clearance reaches \(2/11\) exactly at \(4/11,5/11,6/11,7/11\) modulo one. The fastest runner is at the observer at all four times. To see that the list is exhaustive, intersect the five slower runners’ lap bands at threshold \(1/7\). In the first half-period the resulting intervals and their unique maxima are

| Slower interval | Upper bound on the slower clearance in the interval | Time of equality at the peak | Peak clearance |
| --- | --- | --- | --- |
| \([15/49,13/42]\) | \(\min(7t-2,2-6t)\) | \(4/13\) | \(2/13\) |
| \([5/14,13/35]\) | \(\min(6t-2,2-5t)\) | \(4/11\) | \(2/11\) |
| \([22/49,13/28]\) | \(\min(7t-3,2-4t)\) | \(5/11\) | \(2/11\) |

Each upper bound comes from the two speeds attaining the interval endpoints. Direct substitution shows equality at the crossing, and reflection gives the other half-period. Only the first interval and its reflection survive. The unique successful pair is \((6,7)\), with times \(4/13\) and \(9/13\) modulo one. [Exact band intersections](grid_search.py) · [Lean pair classification](pair_obstruction.lean)

**Divisibility of endpoint speeds.** Suppose a positive-length slow-good window has endpoints \(L,R\), and the slower speeds attaining the two endpoints both divide \(V\) as integer speed ratios. Then \(NVL\) and \(NVR\) are distinct integers. Between them, including the endpoints, is an integer \(j\) not divisible by \(N\). At \(t=j/(NV)\), all slower speeds clear because \(t\) lies in the window, and \(\|Vt\|=\|j/N\|\ge1/N\). Positive length cannot be dropped from this argument. The same file contains a simultaneous criterion for multiple added speeds using their pairwise least common multiples. [Lean proof](endpoint_divisibility.lean)

**Doubling a good time.** Suppose every slower speed clears \(\delta\le1/3\) at all the times \(2^j t_0\), for \(j\ge0\), and \(Vt_0\) is nonintegral. At least one of these times clears the fastest speed as well. For integer slow speeds and a rational seed of odd denominator, the slower-speed hypothesis takes only one finite cycle of residue checks. Under fastest-pair failure, the full slow-good window containing the successful iterate survives.

To prove this, write \(r(x)=\|x\|\). If both \(x\) and \(2x\) have distance strictly below \(\delta\), their nearest integers must be \(m\) and \(2m\). Any other integer would be at distance at least \(1-2r(x)>1-2\delta\ge\delta\) from \(2x\). Thus the distance doubles on each unsuccessful step. Since \(r(Vt_0)>0\), choose any \(k\) with \(2^k r(Vt_0)\ge\delta\). Some iterate with \(j\le k\) must succeed. The Lean proof also treats any integer multiplier \(b\ge2\) at thresholds \(\delta\le1/(b+1)\). This constant is sharp for the escape statement. At \(x=1/(b+1)\), multiplication by \(b\) alternates between \(x\) and \(-x\) modulo one. [Lean orbit certificate](orbit_escape.lean)

Multiplication by five works in the six-speed example above. Starting at \(6/13\), the numerators cycle through \(6,4,7,9\) modulo 13. At each time the five slower speeds have clearance at least \(2/13\). Speed 11 starts at clearance \(1/13\) and reaches \(5/13\) in one step, at \(30/13\equiv4/13\pmod1\). [Lean check of the complete orbit](orbit_escape.lean)

## A modular obstruction for a putative counterexample

For integer speeds let \(2\le d\le N\) and suppose no slower speed is divisible by \(d\). If \(d\nmid V\), time \(1/d\) already works. Otherwise take an integer \(a\) coprime to \(d\), \(1\le a<d\), and assume
\[
    d u\le (N-d)V
    \quad\text{for every slower speed }u\text{ with }au\equiv-1\pmod d .
\]
Then \(t=a/d+1/(NV)\) is a full witness. The fastest phase is \(1/N\) modulo one. Each slower phase starts at \(r/d\), \(1\le r\le d-1\), and moves forward by \(u/(NV)<1/N\). If \(r\le d-2\), it stays in the allowed band because \(2/d\ge2/N\). If \(r=d-1\), the displayed speed inequality is exactly the condition for staying within the upper boundary. At \(a/d\) the fastest phase is zero. Since the slow phases stay good throughout this shift, the endpoint theorem further implies a fastest grid succeeds in that window. [Lean witness in integer numerator form](residue_shift.lean)

Two consequences for the stationary-observer integer problem follow.

* For \(d\le N/2\) the speed inequality holds automatically. In any counterexample every integer \(d\) from 2 through \(\lfloor N/2\rfloor\) must divide at least one **slower** speed.
* If \(N\) is prime and no slower speed is divisible by \(N\), a full witness always exists. There are \(N-2\) slower speeds and \(N-1\) nonzero residues. Choose a missing residue \(c\) and set \(a=-c^{-1}\pmod N\). No slower speed then has \(au\equiv-1\pmod N\). The shift applies when \(N\mid V\), and \(1/N\) works otherwise.

These conditions do not exhaust the possible speed configurations. In particular the two-time argument needs a pair with sufficient phase separation. The universal equivalence supplies no such pair by itself.
