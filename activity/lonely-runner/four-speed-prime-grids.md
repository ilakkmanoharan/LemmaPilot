# Prime pairwise grids for four integer relative speeds

Consider four positive integer speeds and a pair whose sum is prime \(p\). Suppose all four speeds are nonzero modulo \(p\). On the grid \(a/p\) the two paired speeds have opposite residues and give identical distances. Keep one of them and call the three remaining residues \(x,y,z\).

**Theorem.** If \(p\notin\{7,11,13\}\), some time on this grid gives clearance at least \(1/5\). For the three exceptional primes, the table below classifies all failures. To use it, divide all three residues by the first in \(\mathbb F_p\), replace each residue by its smaller absolute representative, and sort the last two. Common dilation, sign changes, and permutations preserve the existence of a good numerator.

| Prime | Normalized triples for which the grid fails |
| --- | --- |
| 7 | (1, 2, 3) |
| 11 | (1, 2, 3), (1, 3, 4), (1, 4, 5) |
| 13 | (1, 3, 4) |

**Proof for primes greater than 1000.** Partition \([0,p)^3\) into 1000 half-open cubes of side \(p/10\) and place the 1001 points given by the least residues of \(h(x,y,z)\) for \(h=0,\ldots,1000\). Two lie in the same cube. Subtract the point with the smaller index from the other, and let \(d\) be the difference of their indices. The coordinate differences are integers \(r_1,r_2,r_3\) with \(0<|r_i|<p/10\). Nonvanishing follows because \(0<d<p\) and the three original residues are nonzero. Each coordinate difference represents \(d\) times the corresponding original residue modulo \(p\).

The three positive speeds \(|r_i|\) have a real time \(t\) of clearance at least \(1/4\) by the [three-speed theorem](three-speeds.md). To apply that result with repetitions, keep each distinct speed once, extend to three distinct positive integer speeds if necessary, and divide by the common gcd, rescaling time afterwards. Round \(pt\) to the nearest integer \(j\). Each distance to the nearest integer decreases by at most \(|r_i|/(2p)<1/20\), so all three distances at \(j/p\) exceed \(1/5\). On the original grid the numerator \(dj\bmod p\) realizes those distances.

**Finite part.** For primes at most 1000, form a bit mask for each absolute residue \(1\le b\le\lfloor p/2\rfloor\). Bit \(a\) is present exactly when \(5\min(ab\bmod p,-ab\bmod p)\ge p\). Numerators up to \(\lfloor p/2\rfloor\) suffice by sign symmetry, and zero always fails. The first normalized residue is 1. A triple fails exactly when the intersection of its three masks is empty. The [exhaustive Python verifier](check_prime_grids.py) checked all 6,168,152 normalized triples, including repetitions and the prime 2, and returned exactly the five entries in the table.

This argument is a computer-assisted classification with a reproducible finite check. It covers pairwise grids satisfying the stated prime and nonvanishing hypotheses.
