# Resolution replay and the pigeonhole principle

Research for the Left to Solve problem `ComplexityTheory.P_ne_NP`.

The replay model turns a refutation built from ordinary steps and cached local
resolution proofs into ordinary DAG resolution. Its line budget is
`A + (M + 1) * 2^s`, with `A` ordinary candidate clauses, `M` renamed clause
bodies, and a common guard footprint of `s` literal occurrences.

The Lean files define the unary pigeonhole CNF for `n+1` pigeons and `n` holes,
check the row-major variable encoding, count input clause and literal
occurrences, and prove unsatisfiability. The theorem
`SatResolutionPigeonhole.transfer` converts any all-line lower bound `L` for
pure resolution into the replay lower bound `L - inputClauseCount`.
`SatResolutionPigeonhole.superpolynomialReplay` then proves the
superpolynomial transfer, including the adjustment for input axiom lines.

The theorem `SatResolutionRestriction.pigeonholeSuperpolynomialResolution`
discharges that source premise inside Lean. For the formula with `n` holes,
`pigeonholeExponentialOfLe` gives a lower bound of `2^m` inference lines
whenever `m ≥ 1` and `144*m ≤ n`. The theorem
`pigeonholeSuperpolynomialReplay` instantiates the replay transfer using the
proved source bound. These results concern resolution and this replay model.
P versus NP remains open.

The proof follows the critical-assignment and restriction approach of
[Beame and Pitassi](https://homes.cs.washington.edu/~beame/papers/focsclause.pdf)
to [Haken's lower bound](https://doi.org/10.1016/0304-3975%2885%2990144-6).

## Reproduce

Run `sh check.sh` with Lean 4.33.1 on PATH, or pass the absolute path to Lean as
the first argument. The check compiles all modules with trust level zero using
only Lean's bundled Std library. The printed axiom dependencies are
`propext`, `Classical.choice` where needed, and `Quot.sound`.

- `SatResolutionCache.lean` transports and lifts individual cache proofs.
- `SatResolutionDag.lean` assembles and shares their proof lines.
- `SatResolutionSlice.lean` trims guards, bounds the output, and removes weakening.
- `SatResolutionParameters.lean` gives exact line counts for a smaller unit-propagation family.
- `SatResolutionPigeonhole.lean` formalizes the unary encoding and the lower-bound transfer.

- `SatResolutionCritical.lean` verifies monotone expansion, the width bottleneck,
  and the greedy counting inequality.
- `SatResolutionRestriction.lean` transports the full inference DAG to each
  smaller grid, preserves the empty clause and the axiom condition, and derives
  the exponential and superpolynomial bounds.

At a fixed width threshold the greedy restriction removes at least a
`1/72` fraction of the tracked wide lines in the range used by the proof.
For every 72 restrictions the surviving count is at most half the initial
count of that block. The smaller grid still has a wide line by the width
bottleneck. Reversing the count gives the exponential bound.

## Bounded-fan-in semantic clause proofs

The DAG proof now allows an arbitrary fan-in bound `r`. A derived clause can
follow by any rule sound on the critical matchings, which includes ordinary
Boolean semantic entailment from the same premises. The root bound for this
system is at least `2^m` inference lines when
`4(r+1)(2r+3)m ≤ n`, where `n` is the number of holes. This specializes to
`144*m ≤ n` at fan-in three.

`SatResolutionStrong.lean` checks admissibility of the usual functionality
and onto axioms, the exponential bound with both sets of axioms, and a
growing-fan-in family. For positive `k), that family allows `k` premises,
uses at most `12(k+1)^3` holes, and still needs at least `2^k` lines.
If fan-in can cover the entire input, one semantic inference suffices.
The bound measures clausal inference lines under the stated fan-in condition.

## Reverse unit propagation

`SatResolutionRup.lean` models RUP with explicit propagation reasons,
deletions, and tautological additions. The hypotheses of a RUP check are the
negated literals of the proposed clause. The budget counts assignments of
fresh unit literals made during propagation. It excludes the assumptions,
deletions, tautologies, and checks that detect an already falsified clause.

Backward conflict analysis compiles a RUP refutation to a pure-resolution DAG
with at most one inference per propagated unit. A RUP addition that detects a
conflict immediately can reuse an available subclause at zero cost. Conversely,
each pure-resolution inference is a RUP addition using at most one propagated
unit. Thus the two proof systems admit refutations under exactly the same
budgets with this accounting.

For unary PHP with `n` holes and any positive `m` satisfying `144*m ≤ n`,
the total propagated-unit count is at least `2^m`. The Lean development also
checks the superpolynomial corollary. This result is about the RUP
unit-propagation budget.

For the RUP definition, see Baek, Carneiro and Heule,
[FRAT](https://www.cs.cmu.edu/~mheule/publications/FRAT-TACAS.pdf), §2.

## RUP clause additions with fresh variables

`SatResolutionRupAdditions.lean` leaves learned clauses free to use any
natural-number variable index. It fixes all variables outside the input
vocabulary to false, drops satisfied clauses, and removes fixed false literals.
The restricted RUP check either preserves the remaining propagations or finds
an earlier conflict. Deletions and tautological additions are preserved by
this projection.

Each projected addition propagates at most one unit for each input variable,
regardless of the variable indices or number of fresh variables in the source
proof. On unary PHP with `n` holes and `a` clause additions, Lean verifies
`2^m ≤ a*(n+1)*n` for positive `m` with `144*m ≤ n`. Consequently
`a ≥ 2^(n/288)` for `n ≥ 9216`, with integer division in the exponent.
The original addition count charges learned and tautological clauses, and
deletions are free.

## RAT/DRAT and the fresh-pivot obstruction

`SatResolutionDrat.lean` uses the asymmetric-resolvent RAT test specified in
[Cruz-Filipe et al., §2](https://www.cs.cmu.edu/~mheule/publications/lrat.pdf).
Lean verifies that RAT preserves satisfiability by repairing a model at its
pivot. It also verifies closure under the earlier variable restriction when
the pivot is retained.

If the restriction fixes the pivot, a legal addition can become illegal.
For example, `(z ∨ x)` is RAT on fresh `z` over the single clause `(¬x)`.
Fixing `z=false` leaves the input unchanged and turns the addition into
`(x)`, which fails both RUP and RAT. The formal example retains a nonempty
projected clause.

The module verifies the three RAT additions for a conjunction definition,
the four RAT additions for Cook's gate `y ↔ a ∨ (b ∧ c)`, and a
clause-count-preserving embedding of extended resolution into DRAT.
Grosof, Zhang and Heule give
polynomial DRAT clause-addition counts for the same pairwise unary encoding
in [Towards the Shortest DRAT Proof of the Pigeonhole Principle](https://www.cs.cmu.edu/~mheule/publications/PoS22-PHP.pdf).
Buss and Thapen's [DRAT and Propagation Redundancy Proofs Without New Variables](https://arxiv.org/abs/1909.00520)
also gives the ingredients for polynomial DRAT refutations of unary PHP
without fresh variables, using deletion. The earlier exponential
clause-addition theorem applies to RUP.


## Cook's full DRAT refutation and addition count

`SatResolutionCook.lean` verifies the entire recursive Cook construction
on the standard unary input, with no external premise. The new variable
for each retained cell is the disjunction of the old cell and the conjunction
that reroutes a pigeon from the deleted hole. Each round checks fresh variable
allocation, adds four RAT clauses per new cell, adds two RUP clauses per
collision, and adds one RUP clause per retained pigeon. The old grid and the
helper clauses are deleted for free, and the last round derives the empty clause.

The resulting cost is the sum of `k^3 + 5*k^2 + 5*k + 1` over
`0 ≤ k < n`. Lean checks the exact closed form as the integer identity
`12 * additionCount n + 8*n = 3*n^4 + 14*n^3 + 3*n^2`, as well as a
quartic upper bound. This is the count for the Cook-style construction
described in §5.2 of the Grosof–Zhang–Heule paper linked above.

## Neural splitting and exact cache work

`SatNeuralCache.lean` gives an unsatisfiable width-three CNF family with
two clauses per selector and a four-clause conflict. Before the selectors
are finished, unit propagation has no effect and the labelled residual
recovers every selector value already chosen. A completed adaptive
selector-first exploration must therefore reach at least `2^n` distinct
residuals. Lean checks that this exceeds every polynomial in the input size,
and that the search performs at least as many cache probes in the stated
cache model.

A separate bound applies if a split schedule has `d` stages and each
stage's residual key is determined by a `w`-bit code. With
`K = d * 2^w`, the model uses at most `2K+1` probes and
`(2K+1)(L+KC)` work. Here `L` bounds local non-lookup work per probe,
including splitting, scoring, propagation, and key construction, and `C`
bounds an exact key comparison. This gives a polynomial bound when the
stage count and local costs are polynomial and the code width is logarithmic.

Run `python3 neural_exact_cache.py` for the independent CPU experiment.
It uses a six-unit neural scorer with structural occurrence features and
identical exact-cache DPLL search for both policies. One policy learns
low-probe first splits from measured runs on small labelled examples.
The selector-first control learns deliberately different priorities. On
held-out sizes with shuffled variable IDs the measured probe counts are:

| Selectors | Selector-first control | Cost-trained policy |
| ---: | ---: | ---: |
| 4 | 63 | 3 |
| 8 | 1,023 | 3 |
| 12 | 16,383 | 3 |

The family contains an independent easy conflict, which the cost-trained
policy finds immediately. The Lean lower bound applies to selector-first
policies using exact labelled residuals and the stated branching rules.
The experiment measures one distribution and does not establish a uniform
bound for arbitrary 3-SAT.

## Component decomposition and renaming-invariant keys

`SatRenamingCache.lean` verifies the satisfiability rules behind both
optimizations. Disjoint components can be solved independently, and a
sign-preserving variable renaming preserves satisfiability. The new
counterexample family uses a hub to keep every selector-phase residual
connected. Each selector's anchor has a different band of negative-literal
occurrence counts. The positive and negative counts together recover the
selector's three states, even under a variable renaming that also reorders
clauses and literals. Unit propagation has no unit clauses to process
during that phase.

Consequently, any completed selector-first exploration on this family
still uses at least `2^n` distinct keys when cache equality requires
sign-preserving renaming. The input uses at most `n*(2*n+7)+5` clauses
of width at most three. The bound concerns the modeled selector-first
policies and canonical keys that preserve variable renaming.

Run `python3 component_renaming_cache.py` for the controlled experiment.
It holds selector priority fixed, compares independent component solving
and exact renaming, and verifies sample keys after variable relabeling.
The experimental canonicalizer refines signed occurrence signatures and
enumerates remaining labelings; its runtime may grow on symmetric inputs.
At eight selectors the counts were:

| Family | Exact labels | Components only | Renaming only | Both |
| --- | ---: | ---: | ---: | ---: |
| Disconnected | 1,023 | 4 | 19 | 4 |
| Connected with anchors | 1,023 | 1,023 | 1,023 | 1,023 |

The values are cache probes, including hits. The controlled splitter is
held fixed across the four columns.

## Adaptive splitting without selector priority

`SatAdaptiveCache.conflictFirstUnits` verifies that branching on the
conflict variable of the connected anchor family produces complementary
units in both children. Unit propagation closes both immediately.
The selector-first assumption is therefore essential to the lower bound
for that family.

Functional pigeonhole grids illustrate a second obstacle.
`restrictAnyHole` checks the Boolean row and column constraints after
choosing any hole for the first pigeon. Row and column exclusions force
all other cells in the chosen row and column to false. Swapping the
chosen column with column zero identifies the surviving grid with the
same smaller grid for every hole choice. `zeroHoleConflict` verifies
the terminal conflict. In the row-splitting model with one cached grid
per size, `mergedRowBranches_exact` gives exactly `n*(n+1)/2` outgoing
hole choices across the expanded grids. This counts choices in a
symmetry-aware strategy. The Lean model uses Boolean grid constraints
and does not implement a general CNF canonicalizer or bound arbitrary
adaptive search.

`SatCacheFrontier.frontierCacheLowerBound` counts at least `2^d` distinct
keys for any full binary prefix of depth `d` whose frontier positions
have pairwise non-isomorphic residuals. The states and branching choices
are unrestricted. The hypotheses must hold for the residuals actually
submitted to the cache after propagation and component decomposition.
The theorem does not give a family that satisfies them for every splitter.

## Asymmetric Tseitin formulas

`SatTseitinCache.restrictParity` verifies the residual charge update.
For a fixed set of `k` edges with a leaf-removal order,
`labelledCharges_count` verifies exactly `2^k` different labelled
charge vectors across all assignments. This counts assignments on a
prescribed edge set before quotienting by residual graph isomorphisms.
It does not assert that a particular splitter will visit those vectors.

Root rigidity does not guarantee injectivity of the cache key.
`fruchtRigid` checks the explicit cubic Frucht graph by a triangle
invariant and six color refinements. In its odd-charge parity CNF,
`fruchtCNFCollision` checks the branches assigning the three edges of
triangle 0–1–7 all false or all true. In both histories, the three
unit propagations assign the same spokes false. The remaining CNF is
identical even with fixed variable names and clause order.
`fruchtRemainingConnected` checks that the remaining edge support is
connected, and the residual has no empty clause or unit clause.
This rules out counting all branch histories as distinct keys from
root asymmetry alone. An all-policy exponential lower bound remains
open for this analysis.

### Supplied logarithmic-width decomposition

**Result.** [SatLogWidth.lean](SatLogWidth.lean) implements bottom-up Boolean
tables for a supplied rooted binary primal tree decomposition. The input
stores every clause at a bag containing its variables. The tree satisfies
the local running-intersection conditions in `valid`. A row is keyed by its
node and the Boolean assignment on that node's bag. `key_sound` proves that
equal keys have the same subtree extension decision. `table_spec` proves the
computed table is exact, and `decideSAT_spec` proves that a nonempty root
table is equivalent to satisfiability. In the soundness direction, child
witnesses glue because every variable they share occurs in the parent bag.
Two checked examples exercise a consistent and an inconsistent sibling join.

For maximum bag size `w`, each node generates at most `2^w` rows. Each
candidate checks its local clauses and scans each already computed child
table at most once. `slots_le` bounds the total reserved work slots by
`4 * nodes * 2^(2*w)`. For combined input size `n` and fixed `k`, if
`nodes <= n+1` and `w <= k * floor(log2(n+1))`, `log_width_work` bounds
the charged work by `4*c*(n+1)^(2*k+4)`. The model charges each slot at most
`c*(n+1)^3` bit operations. A linear scan of up to `n` child bag entries,
each against a linear parent membership scan and log-depth assignment
lookup, fits this charge even if an identifier comparison costs `O(n)`.
Local clause scans and row creation fit the same charge. Row closures share
their tails, and each nonempty enumeration prefix has at most as many
entries as the final enumeration. The formula uses bag cardinality, which
is conventional treewidth plus one for a nonempty decomposition.

**Boundary.** Lean proves the solver and the charged list-scan bound for
inputs already in the valid binary representation. The bit-operation
charge is an explicit cost model, not a verified Lean compiler or hardware
runtime theorem. The module does not formalize DIMACS parsing, certificate
validation, or construction of a decomposition from arbitrary CNF. An
unrestricted CNF need not have logarithmic primal treewidth.

**Plan.** Implement and verify a checker for supplied bags and clause
placement. Then compare the list-scan joins with direct indexing by the
intersection assignment, and compare the resulting exact solver with the
neural branching baseline on instances with certified narrow
decompositions.

This is a Lean formalization of the restricted decomposition approach.
For prior algorithms based on primal, dual, and incidence decompositions,
see [Samer and Szeider, Algorithms for Propositional Model Counting](https://www.ac.tuwien.ac.at/files/pub/SamerSzeider10.pdf).

### Checked decomposition certificates and indexed joins

**Result.** [SatDecompositionChecker.lean](SatDecompositionChecker.lean)
checks clause coverage, running intersection, exact preservation of the
input clause multiset (up to permutation), and the supplied maximum bag
size. `checkDecomposition_spec` proves acceptance iff these conditions hold.
`checkedSAT_spec` ties a returned decision to the original CNF. Lean checks
positive and rejection cases, including an inconsistent formula correctly
returned as UNSAT, a missing clause, an exceeded cap, a disconnected
variable, and a misplaced clause. `overlapKey_spec` proves that equality of
ordered intersection bits is exactly the compatibility check used by a
list scan.

[The benchmark](benchmark_narrow_sat.py) compares Python list scans,
intersection-key hash sets, and the existing cost-trained neural solver.
All three agreed with the expected answers on 12 instances from equality
rings and XOR chains, SAT and UNSAT, at sizes 8, 24, and 64, with at most
three variables per bag. Both DP variants get the same supplied path, while
neural branching gets the same CNF clauses and no path. Training and
certificate preparation are outside the timed regions. Each reported
microsecond timing is the median of seven warmed runs on one machine.

| Size-64 case | List-scan comparisons | Index rows inserted / lookups | Neural residual probes | Median ms scan / index / neural |
| --- | ---: | ---: | ---: | ---: |
| Equality ring SAT | 439 | 127 / 252 | 2 | 0.472 / 0.410 / 1.195 |
| Equality ring UNSAT | 440 | 127 / 252 | 3 | 0.461 / 0.405 / 1.551 |
| XOR chain SAT | 508 | 253 / 256 | 66 | 0.674 / 0.625 / 62.226 |
| XOR chain UNSAT | 252 | 129 / 252 | 129 | 0.611 / 0.577 / 125.914 |

The index had a lower median than scans on all 12 cases in this run, even
though its insertions plus lookups sometimes exceeded the scan comparison
count. These counters measure different operations. The ring neural runs
needed just one split, followed by propagation, which explains their low
probe counts. See [raw results](narrow-sat-benchmark.json). Run
`python3 benchmark_narrow_sat.py` to reproduce the comparison.

**Boundary.** The specification checks a supplied binary decomposition.
The indexed key criterion is proved in Lean, while the benchmark
implementation and its hash-table timing are Python evidence. The checker
uses finite list passes, membership scans and permutation checking.
Its exact bit cost is outside the current Lean work theorem. This small
width-three experiment supplies neither a general performance ordering nor
a polynomial bound for unrestricted SAT.

**Plan.** Connect an executable indexed solver to the Lean table
specification and count its work using a deterministic index. Then increase
bag and separator sizes independently and include checker costs in the
end-to-end comparison.

### Deterministic indexed joins in Lean

**Result.** [SatIndexedJoin.lean](SatIndexedJoin.lean) implements a bit trie,
with one branch per Boolean value and an explicit terminal marker. At each
edge, the solver computes the ordered bag intersection once and builds one
trie from the projected child rows. Membership of a parent projection
agrees with the existential scan of child rows. Lean proves equality of the
whole indexed and scan tables, and equality of the checked SAT decisions,
including rejection of invalid certificates.

A lookup takes at most one step per bit plus one. Insertion takes exactly
one recursive step per bit plus a terminal step. For maximum bag size w
and T tree nodes, the indexed cost ledger reserves at most 6T*2^w slots,
compared with 4T*2^(2w) for linear-scan joins in the previous ledger. The
indexed slots cover node overhead, candidate rows, projection and
insertion for child rows, and at most two lookups per candidate. With at
most n+1 nodes, w <= k*floor(log2(n+1)) and charge c*(n+1)^3 per slot,
Lean proves a bound of 6c*(n+1)^(k+4). The per-slot charge covers generating
and testing rows, scanning identifiers for intersections, constructing
keys from bag assignments, and traversing the trie. It is a defined cost
model for the solver phase.

The native Lean benchmark uses ten sliding-path inputs, both SAT and
UNSAT at separator sizes 4, 6, 8, 10 and 11. Both solvers receive the same
CNF and path certificate. The checker column measures validation alone.
Both solver columns measure validation plus the solve. Each figure is
the median of five runs on one machine. Formula and certificate
construction are outside the timed region.

| Separator | Case | Checker alone (ms) | Scan with checker (ms) | Trie with checker (ms) |
| ---: | --- | ---: | ---: | ---: |
| 4 | SAT | 0.009 | 0.177 | 0.094 |
| 8 | SAT | 0.014 | 31.933 | 2.956 |
| 10 | SAT | 0.017 | 496.208 | 15.215 |
| 11 | SAT | 0.019 | 2013.585 | 35.120 |
| 11 | UNSAT | 0.020 | 1822.928 | 32.982 |

See the [raw data](indexed-join-benchmark.csv) and
[Lean benchmark](BenchmarkIndexedJoin.lean). Reproduce with
`./benchmark-indexed.sh /path/to/lean /path/to/leanc`.
The [Left to Solve note](left-to-solve-h1-h3.txt) states H1–H3 for the
unrestricted solver separately.

**Boundary.** The indexed theorem bounds solver work in the charged model
for a supplied decomposition. The checker was included in both timing
columns, and its formal bit-cost bound remains separate. The benchmark
covers sliding paths and compares the two Lean table solvers. Its timings
do not establish a general speed ordering or an unrestricted SAT bound.

**Plan.** Formalize the checker's complete cost ledger, then benchmark
branching tree shapes and independently vary bag size, separator size and
feasible table density.

### Checker bit-cost bound and branching decompositions

**Result.** [SatCheckerCost.lean](SatCheckerCost.lean) reserves token
operations for coverage, parent-child overlap, sibling overlap, support
reconstruction, clause permutation, width and formula reconstruction.
It checks that a membership scan visits at most one cell per entry plus
its terminal test. For the permutation check, it proves an upper bound
on both scans per placed clause while the remaining input cannot grow.
Each clause comparison has at most the placed clause length plus its
terminal step. The tree ledger has at most quadratic local cost at each
node. Lean proves at most `48*(n+1)^3` token operations in the resulting
ledger when both structural sizes are at most n. For an explicit encoding
of at most n bits, each token operation is charged at most `c*(n+1)` bit
operations, giving `48*c*(n+1)^4`. The reserve includes some scans that
short-circuit on invalid certificates.

The native Lean benchmark uses full binary trees with seven nonempty bags
and eight empty children. Every branch carries a common separator. Private
variables enlarge the bags independently. All 14 SAT and UNSAT cases
matched the expected answer in both solvers, with separators of 4–12 and
bags of 5–13 variables. Both solver timings include certificate validation.
The checker column is validation alone. Each figure is the median of
three runs on one machine.

| Separator | Bag | Case | Checker (ms) | Scan with checker (ms) | Trie with checker (ms) |
| ---: | ---: | --- | ---: | ---: | ---: |
| 10 | 12 | SAT | 0.004 | 388.260 | 13.072 |
| 10 | 12 | UNSAT | 0.004 | 255.248 | 11.628 |
| 12 | 13 | SAT | 0.004 | 3176.828 | 37.684 |
| 12 | 13 | UNSAT | 0.004 | 2006.030 | 30.991 |

Reproduce using `./benchmark-branching.sh /path/to/lean /path/to/leanc`.
See [raw data](branching-checker-benchmark.csv) and the
[Lean generator](BenchmarkBranchingChecker.lean).

**Boundary.** The formal result bounds the explicitly defined bit-cost
ledger over a supplied encoding. It does not verify a parser, Lean's native
compiler, or hardware latency. The branching benchmark uses a single
common separator and synthetic clauses. The checker and solver results
remain conditional on being supplied a sufficiently narrow valid
decomposition for the polynomial SAT claim.

**Plan.** Measure cases with different edge separators and more variable
table density, then verify encoding and decoding and connect the checker
and index ledgers to one machine-level cost specification.

### Canonical bit packets and the combined bit-cost bound

**Result.** [SatEncodedCost.lean](SatEncodedCost.lean) implements a canonical
encoding of a CNF, its binary-tree certificate, and a claimed bag-size cap.
Numerals use tagged little-endian bits; separate tags frame lists and tree
nodes. Lean proves that encoding followed by decoding recovers the original
packet and that every successful decode re-encodes to exactly the input
bits. Trailing data and truncated numerals are covered by rejection
examples. Lean also proves that every returned SAT decision is correct
for the decoded input CNF, using the already-verified certificate checker
and trie-table equivalence.

Let n be the actual length of the input bit list and fix k. The executable
caps the accepted bag size at the smaller of the supplied cap and
`k * floor(log2(n+1))`. The encoded length dominates the charged structural
sizes and the number of certificate nodes. Lean proves the combined
bound `55*c*(n+1)^(k+4)` in the explicit bit-cost ledger, with a fixed scale
c. The component envelopes are `c*(n+1)^3` for decoding and canonical
re-encoding, `48*c*(n+1)^4` for checking, and
`6*c*(n+1)^(k+4)` for the trie solver. A malformed packet accrues only the
codec charge. A decoded packet with an invalid certificate accrues codec
and checking charges. The codec envelope models bounded-length integer
arithmetic, sequential input consumption and repeated list copies. The Lean
theorem verifies the composition of these charges. It does not count
instructions emitted by the native compiler or verify a Turing-machine
implementation of the stages.

**Benchmark.** [BenchmarkEncoded.lean](BenchmarkEncoded.lean) constructs
balanced branching trees whose edges inherit alternate prefixes and
suffixes of the parent bag, with fresh identifiers for other variables.
At each shape, a positive wide clause creates dense tables, while
alternating positive units create sparse tables. The two variants have
different CNFs and packet lengths. Within a case, scan and trie receive
identical bit packets. All eight SAT cases matched the generated witness
condition (the all-true assignment satisfies every clause) and both solver
results. The totals include decoding, certificate validation and solving.
Each reported time is the native Lean median of three runs on one machine.
Retained rows are summed across seven nonempty bags and counted separately
from timing.

| Bag | Edge separators | Table density | Retained / candidate rows | Decode (ms) | Scan total (ms) | Trie total (ms) |
| ---: | --- | --- | --- | ---: | ---: | ---: |
| 8 | 2–6 | dense | 1,785 / 1,792 | 0.059 | 1.464 | 0.553 |
| 8 | 2–6 | sparse | 112 / 1,792 | 0.040 | 0.202 | 0.196 |
| 12 | 2–10 | dense | 28,665 / 28,672 | 0.086 | 227.313 | 12.718 |
| 12 | 2–10 | sparse | 448 / 28,672 | 0.065 | 2.578 | 2.301 |
| 12 | 8–11 | dense | 28,665 / 28,672 | 0.081 | 549.203 | 18.887 |
| 12 | 8–11 | sparse | 260 / 28,672 | 0.059 | 2.752 | 2.402 |

See [raw results](encoded-benchmark.csv). Reproduce with
`./benchmark-encoded.sh /path/to/lean /path/to/leanc`.

**Boundary.** The bound depends on a supplied narrow valid decomposition
for a SAT decision. The benchmark uses SAT instances with structured
positive clauses, and the timing comparisons are specific to this corpus.
The bit-cost ledger abstracts the implementation of arithmetic, addressing
and memory operations rather than verifying an executable bit machine.

**Plan.** Refine the ledger to an explicit instrumented bit-machine model,
prove a simulation for the three stages, and extend the benchmark to
UNSAT instances with controlled density and independent variation of
separator size and branching depth.

### Bit-machine simulations and UNSAT benchmarks

**Result.** [SatBitMachine.lean](SatBitMachine.lean) defines an executable
read/write/stop transition machine with a read-only input stream and a
reverse output tape. Lean verifies three simulations:
- The tagged numeral reader emits the correct binary digits and stops at
  the correct input suffix, within `2*inputBits+2` transitions.
- Exact bit comparison, including EOF, takes at most
  `expectedBits+2` transitions. The staged decoder uses it for canonical
  packet checks, and the checker uses it for identifier membership and
  exact clause comparison in permutation checking.
- Lookup in a supplied read-only trie agrees with the trie
  specification within `keyBits+2` transitions.

The staged decoder, checker and table functions use these machine
operations and Lean proves that `stagedRun` returns exactly the same
`Option Bool` as the existing encoded solver on every input. A sequence
of m dispatched calls of width at most n reserves at most `m*(2*n+2)`
transitions. This theorem counts primitive dispatches given a call list.

The native benchmark compares scan, trie, and staged execution on
16 cases, eight SAT and eight UNSAT, with varying separator sizes and
table densities. The UNSAT instances place opposite units in adjacent
bags sharing that variable. The times include decoding, validation and
solving, and each value is the median of three native runs.

| Bag | Edge separators | Density | Decision | Scan (ms) | Trie (ms) | Staged (ms) |
| ---: | --- | --- | --- | ---: | ---: | ---: |
| 12 | 8–11 | dense | SAT | 587.214 | 19.373 | 28.628 |
| 12 | 8–11 | dense | UNSAT | 281.594 | 14.637 | 20.963 |
| 12 | 8–11 | sparse | SAT | 2.710 | 2.351 | 3.427 |
| 12 | 8–11 | sparse | UNSAT | 2.467 | 2.315 | 3.380 |

See [raw results](bit-machine-benchmark.csv) and the
[generator](BenchmarkBitMachine.lean). Reproduce with
`./benchmark-bit-machine.sh /path/to/lean /path/to/leanc`.

**Boundary.** Parsing control, numeral interpretation, certificate
traversals, table enumeration, trie insertion, and memory allocation
and addressing still use host Lean operations. Trie lookup assumes its
read-only node references are already available. The equality theorem
connects the staged solver's answers to the encoded solver, while the
transition theorems bound the individual machine primitives. An
end-to-end machine execution within the preceding bit-cost ledger has
not yet been proved.

**Plan.** Put the remaining parser stack, tree traversals and trie
allocation in an explicit memory model. Extract the whole execution
trace and charge its address and allocation operations against the
combined bound.

### Explicit stack and bit-addressed index traces

**Result.** [SatMemoryTrace.lean](SatMemoryTrace.lean) adds an explicit
grammar stack, a checker worklist, and a sparse bit-addressed RAM
interface. The grammar stack reads one bit at a time and changes only
its top frame. Lean proves that the grammar pass accepts every canonical
encoding, so adding it as a preflight preserves the packet decoder's
results. The checker worklist replaces recursive tree-node scheduling
and is equivalent to the original checker. Its visit counter charges
only the nodes reached before a local check fails.

The RAM model uses the root-to-node key as a trie address. Each child
has a separate heap. Writing a key allocates its terminal cell
logically; internal nodes are implicit. Lean proves that interpreting
all the scheduled writes and reads on each edge returns exactly the
ordinary trie lookup results. Charging the full address plus two bits
per operation gives at most `indexedSlots t * (w+2)` across the
tree, where w bounds the maximum bag size. The scheduled trace
charges both child queries per candidate even when a local test could
short-circuit. The memory-backed solver returns exactly the same
answer as the existing encoded solver.

For grammar steps, checker visits, and RAM reads and writes taken
together, Lean proves `coveredTrace_le_packetLedger` and the resulting
`55*(n+1)^(k+4)` bound, including malformed or rejected packets.
Here grammar and worklist steps are abstract stack units, while a
RAM event is charged for its bit address.

**Boundary.** This proves a bound on the specified trace, not on all
machine operations of the solver. The grammar stack is a validating
preflight rather than a replacement for packet construction. Local
checker scans and supports, row enumeration, key generation, and an
implementation of the sparse RAM still execute outside that trace.
The function-valued heap is a model of random access; its host
implementation is not treated as a constant-time lookup.

**Plan.** Make the parser stack construct packet cells directly.
Replace local checker list scans and row/key construction with
instrumented heap programs, then prove that the sparse address
interface has an implementation with a charged simulation.

### Finite arrays for packet reads, checker scans, and SAT tables

**Result.** [SatConcreteRAM.lean](SatConcreteRAM.lean) implements packet
construction from numeric addresses into a finite input array, with a
cursor shared by numeral, literal, list and tree parsers. The parser
constructs the packet and validates the canonical encoding. Lean
proves the cursor's remaining suffix agrees with the reference parser
throughout, and the final output agrees with the reference decoder
for every bit string, including malformed input.

Local coverage and overlap scans use arrays. The identifier membership
scan counts its comparisons, which Lean bounds by its remaining fuel.
Rows are enumerated in arrays and projected keys are generated by array
mapping. For a child separator of width w, the direct-address index
allocates exactly 2^w Boolean cells. Lean verifies that binary ranking is
injective at a fixed width, the index stays in bounds, reads reflect
the inserted keys, and the table equals the trie table. Consequently
the entire finite-array solver returns the same decision or rejection
as the reference encoded solver. The replay passes under Lean 4.33.1
with trust level zero. An executable smoke run compared all 1,023 bit
strings of length 0–9 and exercised six valid or malformed packet cases.

**Cost.** The finite-array solver ledger charges both zero-filled
address arrays at every node in addition to its previous slot budget.
Lean proves at most `8T*2^w` solver slots for T nodes and maximum bag
size w. It also counts intermediate row descriptors. With n input
bits and a fixed width factor k, Lean proves a whole-packet ledger of
`57c(n+1)^(k+4)`, covering the codec reserve, checker, index initialization,
and solver. The increase from 55 to 57 is the explicit charge for
dense index initialization. Rejected certificates do not incur solver
charges.

**Boundary.** This is a verified bound on the stated bit-charge ledger,
not a complete trace-to-ledger proof for every operation of the finite
array program. The cursor constructs structured packet values, and
row descriptors still contain assignment closures. The parser and
checker retain some structural list operations, and the cost model
assumes bounded-width addressed operations without proving Lean's actual
copying, allocation, or compiler costs.

**Plan.** Replace the remaining packet and assignment objects with flat
arena records and explicit addresses. Instrument the remaining
operations, then prove the generated trace is dominated by the packet
ledger under a specified RAM transition semantics.

### Flat arena for packet, row, and projected-key transfers

**Result.** [SatFlatArena.lean](SatFlatArena.lean) adds a flat Boolean
arena and region descriptors carrying a start address and length.
The arena interface emits an event with the address for every explicit
cell read or append. Lean proves the region read returns the original
bits and that a write/read round trip emits exactly two events per bit.
The input packet is stored as one contiguous canonical bit region and
decoded at the boundary. Saved rows contain only bit cells in bag order,
and the child-separator keys also round-trip through arena regions.
Lean proves that interpreting these rows gives the original assignment
table, including bags with repeated variable IDs. The encoded SAT decision
or rejection is unchanged on all bit strings.

The scheduled arena trace includes candidate rows, retained rows, and
both child-key projections per candidate, even when a Boolean test may
short-circuit. Lean proves the exact event count for that schedule and
bounds it by `12T w 2^w` for T tree nodes and maximum bag size w. The
whole-packet ledger adds at most `2c(n+1)^3` for packet transfers and
`12c(n+1)^(k+4)` for row/key transfers to the previous finite-array
reserve. The theorem `flat_packet_bound` gives the resulting
`71c(n+1)^(k+4)` at the stated per-event charge, for input length n
and fixed logarithmic width factor k. A smoke run matched the reference
on all 1,023 bit strings of length 0–9 and exercised six SAT, UNSAT,
trailing-data and cap cases. The full Lean replay passes.

**Boundary.** The exact event count covers the scheduled arena transfers.
It is not a full execution trace of the program. The decoder reconstructs
structured packet objects at the boundary. Internal host operations in
packet parsing, checker scans, row and key evaluation, direct-address
index operations, and allocation are not emitted into the arena log.
The whole-packet inequality composes their earlier resource reserves
with the checked transfer schedule; it does not prove that every native
operation is covered.

**Plan.** Make the checker consume flat packet records directly and
make the table solver retain and read only arena addresses. Emit control,
index, and allocator events in one interpreter, then prove a simulation
and one complete trace-to-ledger theorem.

### Compiled checker records and a shared RAM interpreter

**Result.** [SatUnifiedRAM.lean](SatUnifiedRAM.lean) implements one
interpreter that emits control, allocation, addressed-read, index-read,
and index-write events. The checker program consumes flat word records
and does not inspect a `Tree` during execution. Coverage and separator
tests compile to scans of variable-ID cells. Clause placement is checked
by tallying occurrences of injectively encoded clause words; it checks
multiplicity, including duplicates, and does not assume clause order.
Width comparison reads its two values from the same RAM. Lean proves that
the checker program's result equals the previous decomposition checker.

The indexed join uses the same interpreter to allocate and zero each
edge table, insert child keys and read lookups. Lean proves the exact
edge event count and the answer equivalence for the combined solver,
including rejected packets. The scheduled index trace reserves both
child lookups for every candidate, even where execution might
short-circuit. The smoke run compared all 1,023 bit strings of length
0–9 and exercised six SAT, UNSAT, trailing-data and cap cases. The full
Lean replay passes.

**Bound.** With input length n, the checker program emits at most
`246*(n+1)^3` events. Its reserve pays for all address checks in coverage,
overlap and clause tallies, and the width comparison. The scheduled index
events fit the finite-array slot budget, including every allocated
cell. Charging checker events at `c*(n+1)` and index events at
`c*(n+1)^3`, Lean proves the combined bound
`254*c*(n+1)^(k+4)` for the emitted work, with fixed logarithmic
width factor k and no solver cost on rejected certificates.

**Boundary.** Compilation still obtains a structured certificate from
the existing cursor decoder and emits flat checker records in the host.
Support construction, clause-word encoding, row/key generation and
local row satisfaction, and the native implementation of array and log
operations are not executed by this interpreter. The bound covers the
checker and index events defined above, not a complete execution trace
from the original packet bits.

**Plan.** Produce the checker records directly from a decoded arena
cursor, and compile row enumeration, key extraction and local clause
evaluation to the same instruction set. Bound the emitted instructions
of that complete pipeline and relate the model's word operations to bit
steps without relying on unmetered compilation.

### Interpreted input reads, instruction emission, rows, and keys

**Result.** [SatInterpretedFrontend.lean](SatInterpretedFrontend.lean)
routes packet reads through the same RAM interpreter used by the checker
and index. Its effectful cursor constructs numerals, literals, CNFs and
trees through a short-circuiting reader that preserves the read log on
failure. Lean proves agreement with the reference decoder and at most
`n+1` input-read events for n input bits, including malformed inputs.

The interpreter also allocates the flat checker instruction array.
Lean proves one allocation per emitted instruction and equality of the
loaded program with the lowered checker code. The row generator creates
successive rows by emitting a prefix bit and copying each tail cell
through addressed RAM instructions. Projected keys are read through
addressed instructions, with a verified first-occurrence convention
for repeated variables. Lean verifies that the combined solver agrees
with the encoded reference on every input.

**Bound.** In the stated bit-cost model, the decoded packet read events,
checker instruction emission, checker and scheduled index events, and
scheduled row/key events together cost at most `345c(n+1)^(k+4)` for
fixed logarithmic width factor k. The charge includes at most one extra
input-read event on EOF rejection. The row/key preparation schedule
reserves both projected queries for every candidate, even when a later
test can skip one. The smoke run compared all 1,023 strings of length
0–9 and exercised six SAT, UNSAT, trailing-data, and cap cases.

**Boundary.** The bound covers emitted operations, not a complete
machine trace. The grammar continuation control constructs host packet
values. Canonical re-encoding, support and clause-word construction,
lowering checker instructions before emission, key-address selection,
and local row-clause evaluation still use host code. The charged model
does not simulate Lean compiler or memory-management instructions.

**Plan.** Lower the remaining grammar and compiler control to an
explicit instruction machine, including canonical re-encoding, address
selection, and clause evaluation. Verify a trace theorem for those
operations and compose it with the emitted-event bound.
