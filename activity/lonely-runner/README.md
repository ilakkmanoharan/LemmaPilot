# Which pairs give a lonely time?

Fix one observer and let \(m\) be the number of moving relative speeds. The target distance is \(1/(m+1)\). A pair of distinct positive absolute speeds \(u,v\) supplies the times \(a/(u+v)\) for nonnegative integers \(a\). The two speeds have the same distance to the observer at each such time. For integer inputs, Kravitz's Proposition 2.1 shows that testing all distinct pairs suffices to find the maximum when there are at least two distinct speeds. [Published pair-sum formula](https://escholarship.org/uc/item/3wx931fh)

## When every pair containing the fastest speed fails

Universal interval survival is equivalent to the full witness problem. For the family \(1,\ldots,s-1,s+1,s+3/2\) with \(s\ge3\), every fastest pair fails exactly when \(30\mid s\). The slower pair \(1,s-1\) then supplies \(1/s\), and an entire interval around that time clears every speed. Lean checked both the classification and the interval. [Equivalence and survival criteria](interval-survival.md) · [Exact family classification](half-integer-family.md) · [Single-hole core with arbitrary faster integer speed](missing-nonunit-core.md)

For the same slower speeds and every \(s\ge3\), an exact test decides each fastest partner for any rational fastest speed. For every noninteger \(V=P/Q>s+1\), an integer shift of \(1/s\) on the pair \((1,s-1)\) has strict clearance and an explicit positive-length interval around it. Every reduced denominator \(Q\ge2\) admits infinitely many configurations where all fastest pairs fail. For arbitrary positive integer slower speeds, a translate of each existing slower window survives fastest-pair failure when \(\delta\le(Q-1)/(2Q)\). [Partner rule and proofs](rational-grid-rule.md) · [Translation theorem](integer_translates.lean) · [Exact selector](select_rational_grid.py)

For existence of the slower window itself, a computer-assisted proof covers all sets where every speed except one lies in \(\{g,2g,\ldots,48g\}\) for some positive integer \(g\). The remaining speed is unbounded. A separate Lean proof covers arbitrarily many slower speeds with restrictions on their divisibility by powers of an integer. [Slower-window existence and verification](slower-window-existence.md)

For primitive integer speeds with all but the two largest at most 20, pair the second-fastest with the **first, second, fourth or sixth smallest** among the remaining speeds. Skip ranks beyond the end of the list. At least one of those pairs works. This computer-assisted result covers arbitrary values of the two largest speeds. Four disjoint examples show why three fixed ascending ranks cannot suffice across this range. [Proof, examples and exhaustive verifier](two-fastest-survey.md)

For arbitrary positive speeds there is a geometric rule. Find the closed intervals of time on which the slower speeds all clear the target. Under the fastest-pair failure hypothesis, testing the fastest speed at the left endpoint decides whether the whole interval survives. In a surviving interval, pick the two slower speeds that determine its endpoints. The rule finds a pair whenever a lonely time exists. [Endpoint formula, proof and width criterion](fallback-windows.md) · [Lean lemmas](window_fallback.lean)

For rational inputs the [pair selector](pick_pair.py) tests the four preferred partners using short denominators, then uses other arithmetic certificates or the interval rule as needed. It returns the pair, time and exact clearance. For example, running it with arguments \(\,1\ \ 4\ \ 5\ \ 6\ \ 7\ \ 11\,\) returns \(6,7\) at \(4/13\), with clearance \(2/13\).

| Speed configuration at the observer | Pair selection result |
| --- | --- |
| Three distinct positive integer speeds | The two fastest work except for rescalings of \((1,2,3)\), where the slowest and fastest work. [Proof](three-speeds.md) |
| Four distinct positive real speeds | At least one pair containing the fastest speed works. The two fastest work except on eight tuples up to common rescaling. [Exceptions, witnesses and proof](four-speed-pair-selection.md) |
| Five positive speeds \(2,6,8,10,11\) | Every pair joining 11 to a different speed fails. Pair \(8,10\) works at \(4/18\), with clearance \(2/9\). |
| Six positive speeds \(1,4,5,6,7,11\) | Only \(6,7\) works, at \(4/13\) and \(9/13\) modulo one. Clearance is \(2/13\), above the target \(1/7\). The certificate also tests self-pairs. [Lean certificate](pair_obstruction.lean) |
| Progression \(s,2s,\ldots,(m-1)s\) and one arbitrary positive real speed \(V\) | At least one pair containing \(V\) works for every \(m\ge2\). Every such pair works when \(V/s\) is irrational. [Construction](progression-core.md) |
| One speed coprime to \(N\) removed from \(1,\ldots,N-1\), then a new fastest speed added | Some pair containing the new fastest speed works at threshold \(1/N\) for every \(N\ge3\). [Construction](missing-unit-core.md) |
| Five speeds \(1,d,d+1,2d+1,3d-1\), \(d\ge3\) odd | Pairing the fastest with \(1\) always fails. Pairing it with \(d+1\) always works. [Exact grid maxima](five-speed-family.md) · [Lean proof of failure and success](five_speed_family.lean) |

For general \(m\), the [conditional finite bound](fastest-finiteness.md) assumes the conjecture for \(m-1\) moving speeds. Under that assumption, only finitely many primitive integer tuples can fail on every pair containing the fastest speed. The proof gives an explicit bound and an extension to other designated speeds. A separate [rounding lemma](grid_rounding.lean) produces a numerator when a retained set has enough clearance to accommodate rounding to the desired grid.

## An exact survey with an unbounded fastest speed

The slower speeds range over all \((m-1)\)-element subsets of \(\{1,\ldots,20\}\). The largest integer speed \(V\) ranges over **all** integers greater than the second largest. Counts refer to primitive tuples, meaning that all \(m\) speeds together have greatest common divisor one.

| Moving speeds \(m\) | Slower sets | Tuples where at least one fastest pair fails | Tuples where every fastest pair fails |
| ---: | ---: | ---: | ---: |
| 2 | 20 | 0 | 0 |
| 3 | 190 | 3 | 0 |
| 4 | 1,140 | 60 | 0 |
| 5 | 4,845 | 2,343 | 1 |
| 6 | 15,504 | 13,665 | 2 |
| 7 | 38,760 | 77,640 | 3 |
| 18 | 1,140 | 62,907 | 0 |
| 19 | 190 | 16,123 | 0 |
| 20 | 20 | 2,955 | 0 |
| 21 | 1 | 397 | 0 |

All six configurations in the last column have a successful pair of slower speeds. The five-speed tuple is \((2,6,8,10,11)\). The six-speed tuples are \((1,4,5,6,7,11)\) and \((2,6,8,10,14,15)\). The seven-speed tuples have slower speeds \(1,3,4,5,7,11\) and fastest speed 16, 18 or 22.

To cover unbounded \(V\), intersect the closed good-time intervals for the slower speeds at threshold \(1/(m+1)\). Each case in the table has a positive-length intersection component. If the widest component has length \(w\), every grid with \(q\ge\lceil1/w\rceil\) meets it. For smaller \(q\), the program checks whether any component \([l,r]\) satisfies \(\lceil ql\rceil\le\lfloor qr\rfloor\). On \(q=V+u\), the fastest speed copies the clearance of the retained speed \(u\). Thus the finite scan finds every exceptional \(V\). It uses rational interval endpoints throughout.

An independent computation for \(m=18,19,20,21\) finds rational times with strict clearance for each set of slower speeds. For each residue class of \(V\) modulo a witness denominator, it chooses a partner that keeps the rounding error within that clearance. Across all 1,351 slower sets, 4,340 remaining cases required direct numerator checks. The largest sufficient cutoffs on \(V\) for the four counts respectively were 198, 190, 220 and 231. [Independent verification](check_dense_cores.py)

The Lean 4.33.1 kernel checked the individual lemmas on rounding, the unique successful pair, the odd-parameter five-speed family, and the consecutive-core construction for arbitrary rational \(V/s>0\). The four-speed classification uses a written argument and exact finite enumeration. [Consecutive-core Lean theorem](consecutive-core.lean)

Run the following commands with Python 3.9 or later from this directory.

~~~sh
python3 grid_search.py --speeds 1 4 5 6 7 11
python3 grid_search.py --slower-limit 20 --min-count 2 --max-count 7
python3 grid_search.py --slower-limit 20 --min-count 18 --max-count 21
python3 check_prime_grids.py
python3 check_composite_grids.py
python3 check_dense_cores.py
~~~

These are intermediate results for a fixed observer. The general real-speed theorem for every runner and every configuration remains open. [Left to Solve assignment](https://lefttosolve.com/p/LonelyRunnerConjecture.lonely_runner_conjecture)
