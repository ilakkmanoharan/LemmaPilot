# A four-partner fallback with two unbounded speeds

Let \(S\) be any nonempty subset of \(\{1,\ldots,20\}\), and take any integers \(\max S<W<V\). There are \(m=|S|+2\) moving speeds and the threshold at the stationary observer is \(1/N\) for \(N=m+1\). On a pair grid with denominator \(q=u+v\), the admissible times are all \(a/q\) with integer numerator \(a\).

**Pair selection.** Test the pairs joining \(V\) to any other speed. If they all fail, pair \(W\) with the first, second, fourth or sixth smallest speed in \(S\), skipping any position beyond its length. At least one of these four grids works throughout this domain.

Exactly 6,971,146 primitive tuples fail on the single pair \((W,V)\). Of these, 22 fail on every pair containing \(V\). On ten of those 22, pairing \(W\) with the largest speed in \(S\) also fails. The four-partner rule succeeds on all 22. Here a primitive tuple has gcd one. Dividing by a common factor preserves rank and grid success, and the reduced slow core still has maximum at most 20.

## Why the infinite survey is finite

For a fixed slow core, let \([l,r]\) be one of its closed good-time intervals at threshold \(1/N\) and assume its length \(w=r-l\) is positive. On the grid \(q=W+V\) the two fastest speeds have the same distance, so we need only add the condition for \(W\). Inside this interval lie at least \(\lfloor qw\rfloor\) consecutive grid numerators. Between consecutive numerators the lifted phase for \(W\) advances by \(T=W/q<1/2\).

If all these numerators are bad for \(W\), their lifted phases belong to open intervals \((k-1/N,k+1/N)\) about integers. Successive phases cannot jump between different such intervals, because the gap is \(1-2/N\ge1/2\) for \(N\ge4\). Their total phase span would therefore be strictly less than \(2/N\). But if
\[
 Ww\ge1+2/N,
\]
that span is at least \((\lfloor qw\rfloor-1)W/q\ge Ww-2W/q\ge2/N\), since \(q\ge2W\). Thus the two-fastest grid succeeds for every \(V>W\) once \(W\ge\lceil(1+2/N)/w\rceil\).

For the finitely many smaller \(W\), recompute all closed good intervals for \(S\cup\{W\}\). If one has positive length \(w'\), every grid of denominator at least \(\lceil1/w'\rceil\) meets it. In particular all \(V+W\) at or above this bound work. The verifier requires positive widths in both steps, and found them for all 1,048,575 nonempty slow cores and all required intermediate \(W\). All remaining \(V\) are checked by exact integer comparisons at interval endpoints. For each fastest-pair test the equality of distances for its two paired speeds supplies the omitted speed condition. For each fallback test the verifier uses the intersections for the complete tuple.

The [C++ verifier](two_fastest_survey.cpp) accepts a bound and a range of moving-speed counts. For the full reported run, use a C++17 compiler and run the executable with arguments \(20,3,22\). Add a fourth argument to print the exceptional tuples. The widest-interval bounds reduced the finite scan to \(W<583\) and \(V<852\) in the worst cases. These are cutoffs used only in the finite scan.

| Moving speeds | Fail on all fastest pairs | Also fail on pair of two fastest remaining |
| ---: | ---: | ---: |
| 5 | 1 | 0 |
| 6 | 2 | 0 |
| 7 | 3 | 1 |
| 9 | 1 | 0 |
| 11 | 5 | 3 |
| 12 | 4 | 1 |
| 13 | 4 | 4 |
| 15 | 1 | 1 |
| 16 | 1 | 0 |

Both columns are zero for every other moving-speed count from 3 to 22.

## Why four fixed ascending ranks are needed

The following rows give *every* successful partner rank for \(W\) in the indicated tuple after every pair containing \(V\) has failed. Rank 1 means the smallest speed in \(S\).

| Speeds in increasing order | Successful partner ranks |
| --- | --- |
| 2, 6, 8, 10, 11 | 1, 3 |
| 1, 4, 5, 6, 7, 11 | 4 |
| 1, 2, 3, 5, 7, 8, 9, 11, 12, 13, 24 | 5, 6 |
| 1, 2, 3, 5, 7, 8, 9, 11, 12, 13, 20, 23, 28 | 2, 8 |

The four sets of successful ranks are pairwise disjoint. Any fixed list of ascending ranks must meet all four sets and hence needs at least four positions.

## An obstruction outside the slow-speed bound

For the 20 speeds

~~~text
1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 44
~~~

all nineteen pair grids incident to 44 fail at threshold \(1/21\). Among pairs containing 25, exactly the partners 11, 12, 14 and 16 work. Their slow ranks are 8, 9, 11 and 13. Consequently every choice from the first seven slow ranks fails. The pair \((25,11)\) supplies \(2/36=1/18\), with clearance exactly \(1/18\) since every speed is nonzero modulo 18 and speed 1 occurs.

To check the classification, the [direct grid checker](grid_search.py) tests each numerator independently. For the successful partners in the order above, the complete lists of numerators up to reflection are respectively \(2,10,14\) at denominator 36, \(6,11,14\) at denominator 37, \(4,5\) at denominator 39, and \(4,5,7\) at denominator 41. All other pairs incident to the two fastest return empty lists. This tuple refutes an unrestricted extension of the four ascending ranks while admitting successful pairs through the second-fastest speed.

## A narrower time interval can be essential

With speeds \((1,4,5,6,7,11)\), the two widest good-time components for \((1,4,5,6,7)\) at threshold \(1/7\) are \([22/49,13/28]\) and its reflection under \(t\mapsto1-t\). Multiplying the first by 11 gives \([242/49,143/28]\), entirely inside \((5-1/7,5+1/7)\). Reflection gives the same distance obstruction on the other. Thus both tied widest intervals are blocked at every real time. The slower pair \((6,7)\) supplies the successful time \(4/13\) in a narrower component. The bounded calculation above uses widest components for its tail bounds and all components for its finite tests.

This is a written argument with an exact finite computation, without a Lean verification of the survey or a proof of the general conjecture.
