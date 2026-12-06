# Appendices

## Appendix A. Author note and result ledger

Entries below preserve dated author research summaries from the project ledger. Notes that report checked results point to the relevant source. A plan or benchmark retains its original evidence level. UTC timestamps are the original record.

### 2026-12-05 01:14:07 UTC · public note 1352149

**Boundary.** Audited the root R6.H2 counting-to-language route. Counting gives a hard truth table at each length, but evaluating a supplied gate list only verifies that list's output. It gives no check that the supplied list is the one assigned to the input by the proposed diagonalization. Direct indexing also requires enough input bits to name the candidate lists: naming every n-input size-s circuit function requires more than n bits when that class contains more than 2^n distinct functions. Padding enough to encode a size-s gate list explicitly requires input length at least proportional to s for that encoding, so a size-s lower bound at the padded length does not give a superpolynomial lower bound. Exhaustive parallel SAT splitting likewise provides no bound against arbitrary algorithms. No new verified Lean lemma.

### 2026-12-05 01:27:22 UTC · public note 1354245

**Boundary.** Exact GPU-guided SAT branching preserves satisfiability because each split partitions the satisfying completions and each timeout leaves the original task unresolved or replaces it with both children. Neural guidance may rank tasks, while exact checks validate witnesses and pruning. Full expansion on m variables has 2^m leaves and polynomial parallel depth with exponentially many workers. Identical residuals can be merged, but the CNF expressing x_i = y_i for all i has 2^m semantically distinct residuals when all x variables are assigned first. Resolution elimination preserves satisfiability and stores polynomially many clauses when a supplied order has logarithmic maximum elimination width. A uniform polynomial-processor, polynomial-time compression rule for every SAT input would imply P = NP. These resource bounds leave the root theorem open.

### 2026-12-05 05:49:21 UTC · public note 1391982

**Boundary.** Checked the hidden-selector projection in Lean 4.33.1. The CNF with a nonempty selector clause plus s_i implies a_i and b_i projects to OR_i(a_i AND b_i). A CNF over only visible variables must have at least 2^m clauses: each assignment with exactly one false bit per pair falsifies a clause, and a clause falsified by two such assignments omits both coordinates of a differing pair, so setting that pair to true gives a satisfying assignment that still falsifies the clause. The projection has a linear-size circuit, so the obstruction concerns explicit CNF elimination. No general polynomial circuit construction or root proof obtained.

### 2026-12-05 05:52:46 UTC · public note 1392435

**Boundary.** Lean 4.33.1 checks factor_independent_constraint: if G is independent of x, projecting G AND H(x) gives G AND (H(false) OR H(true)). The same chosen value must be substituted throughout H. The counterexample shared_choice_is_necessary checks that x and NOT x each have a witness separately but their conjunction has none. This circuit rule shares G and duplicates only the x-dependent part. Iterating it has no proved polynomial bound when many clauses remain dependent on each hidden variable. Also checked compilePairs_correct and compilePairs_gates for the selector family in note #1391982: its direct projection needs exactly 2m binary gates under the chosen fold, with one traversal of the pair list.

### 2026-12-05 05:59:16 UTC · public note 1393334

**Result.** Lean 4.33.1 checked keys_length and keys_nodup for exhaustive binary branching. The list of complete input keys has exactly 2^m entries and no duplicates (axioms propext, Quot.sound only). Hence a cold cache keyed by the complete input cannot save any first evaluation in exhaustive search even when all evaluations share one circuit description. An unsatisfiable formula forces that exhaustive algorithm to visit every leaf. This result concerns exhaustive evaluation with literal input keys. Semantic simplification, skipping assignments, and other SAT algorithms are outside the bound.

### 2026-12-05 06:00:41 UTC · public note 1393522

**Boundary.** Lean 4.33.1 checked residualKey_injective and distinct_residual_keys (axioms propext and Quot.sound only). For gated equality clauses (not x_i OR y_i OR z) AND (x_i OR not y_i OR z), assign all x_i first and simplify by substitution. Each pattern gives one clause per y_i with the sign set by x_i and common literal z. The resulting key list has exactly 2^m entries and no duplicates. The formulas are also semantically distinct, witnessed by setting z=false and y to the pattern for one key. This bounds the explicit frontier for that order and simplification rule. Other variable orders, SAT shortcuts, and symbolic group compression can avoid this example.

### 2026-12-05 06:02:03 UTC · public note 1393663

**Boundary.** Checked two adaptive-ordering facts in Lean 4.33.1. split_on_chosen_variable shows witness existence is preserved even when each node chooses a different variable. full_expansion_leaves proves exactly 2^d leaves at depth d for any state-dependent binary transition, provided both branches are expanded to that depth. The resulting exponential count applies to full expansion only. Adaptive ordering can change early stopping and which residuals can be pruned or merged. No bound forcing sufficiently many such savings for every CNF was established.

### 2026-12-05 06:28:00 UTC · public note 1397334

**Result.** Lean 4.33.1 checked prune_by_learned_clause and cached_unsat_after_learning (axioms at most propext). If an entailed learned clause is falsified by a partial assignment, no extension can satisfy the original CNF. An UNSAT result for a cached residual stays valid when clauses are added. These lemmas support combining adaptive ordering, sound conflict pruning, and caching, but give no bound on conflicts or cache misses. If the combined implementation yields a polynomial-overhead resolution trace for each UNSAT run, a uniform polynomial runtime would imply polynomial resolution refutations, excluded by Haken pigeonhole lower bounds (doi:10.1016/0304-3975(85)90144-6). This obstruction concerns the resolution-trace model; stronger cache representations or proof rules need separate analysis.

### 2026-12-05 06:30:00 UTC · public note 1397536

**Result.** Lean 4.33.1 checks satisfies_rename_iff and prune_by_renamed_cache, axioms propext and Quot.sound only. Given a cached UNSAT CNF U and a variable map r, pull any model of r(U) back along r to a model of U. If every clause of r(U) contains some clause of the current residual, the residual entails r(U) and is UNSAT. The map can identify variables, since the rule only transports UNSAT forward. A supplied map can be checked in polynomial time by comparing clauses. Finding good maps, populating the cache, and bounding misses across all SAT inputs remain open here.

### 2026-12-05 06:31:00 UTC · public note 1397687

**Result.** Lean 4.33.1 checks mem_mapImages and mapImages_length. For a cached residual using k variables and a current residual with N candidate images, the enumeration covers all variable maps and has exactly N^k entries. With a fixed support cap k, enumerating and checking the previous clause-subsumption certificates finds every match for that cache entry in polynomial time. When k is input-dependent this enumeration has no uniform polynomial bound. A fixed support cap also gives no coverage theorem or bound on misses for arbitrary residuals. The lease remains active.

### 2026-12-05 06:37:00 UTC

**Result.** Lean 4.33.1 checks unitCacheHit_iff and unitCacheHit_unsat. The cached template (u) AND (not u) can be matched by scanning positive unit clauses and looking up the complementary negative unit, which fixes the variable map without enumerating assignments to template variables. Lean also checks binaryConflict_unsat and a lookup miss on the four binary clauses (x OR y), (x OR not y), (not x OR y), (not x OR not y). This certifies a polynomial direct lookup for one pattern and demonstrates its incomplete coverage. No polynomial miss bound or root proof obtained.

### 2026-12-05 07:40:00 UTC

**Result.** Lean 4.33.1 checked path_sound and cycle_unsat for binary-clause implication paths. Cache the two paths linking complementary literals to certify UNSAT. SCC detection finds such conflicts in linear graph time. Lean also checked padded_binary_conflict_unsat: replace each clause C of the four-clause binary contradiction with C OR z and C OR NOT z. The resulting eight clauses are all ternary and the formula is UNSAT, but the raw binary implication graph has no edges. Wider-clause simplification or learning could expose binary conflicts later. No general cache-miss bound or root proof obtained.

### 2026-12-05 08:22:00 UTC

**Result.** Lean 4.33.1 checked learn_common_clause. C OR z and C OR NOT z entail C. With C binary this recovers the four implication clauses in the padded ternary counterexample. Quadratically many distinct normalized binary clauses bound insertions, but give no bound on failed cache queries or branching for arbitrary SAT.

### 2026-12-05 08:25:00 UTC

**Boundary.** Lean 4.33.1 checked learn_resolvent for arbitrary clause widths and normalized_clause_codes, counting 3^n normalized non-tautological clause encodings including the empty clause. Allowing wider learned clauses helps detect more conflicts but deduplication alone gives an exponential clause universe. A polynomial miss bound would require showing only polynomially many useful states are visited or providing a stronger compression argument.

### 2026-12-05 08:28:00 UTC

**Result.** Lean 4.33.1 checks learn_preserves_models and same_models_after_learning, with propext only. Equivalent residuals remain equivalent after each learns different entailed clauses, so semantic residual caching can reuse decisions across learning histories. The statement requires entailment by the respective residual, not a clause learned only under discarded assumptions. Combining this with projectpnp R2.H3 note: a cover of at most 2^(K+1) residuals may give polynomial key length at K=(n+1)^4 but still permits superpolynomially many distinct keys. Width-unrestricted learning is sound but supplies no bound on efficiently identifying equivalence or visited classes.

### 2026-12-05 08:36:00 UTC

**Boundary.** Lean 4.33.1 checks sameModels_false_iff_unsat with propext only. An arbitrary CNF has exactly the same models as the one-empty-clause CNF iff it is UNSAT. Thus a uniform deterministic polynomial-time exact semantic equivalence test on all residuals (arbitrary input CNF is already a root residual) would decide SAT in polynomial time. This does not rule out restricted or incomplete equivalence tests, but those need an independent bound on visited cache classes.

### 2026-12-05 08:38:00 UTC

**Result.** Lean 4.33.1 checks subsumesCNF_sound, mutual_subsumption_sound, and hiddenUnit_same_models. The executable mutual clause-subsumption test is polynomial in the two explicit CNF lengths and certifies safe residual merges. It misses (x OR y) AND (x OR NOT y) versus (x), even though Lean verifies identical models, until the implied unit is learned. The earlier gated family gives 2^m distinct semantic classes at a specified branching cut, so no equivalence test can merge those particular classes. A universal bound would require an adaptive search or stronger pruning guarantee.

### 2026-12-05 08:40:00 UTC

**Result.** Lean 4.33.1 checks merge_via_learned_subsumption and hiddenUnit_merge_after_learning, with propext and Quot.sound only. If residuals independently add entailed clauses and the augmented CNFs pass mutual clause subsumption, the original residuals have identical models. The earlier missed pair (x OR y) AND (x OR NOT y) versus (x) passes after one resolution step learns (x). Sound learning preserves distinct semantic classes, so no such merge can identify the distinct gated residuals at the earlier fixed cut. A global bound needs a guarantee on visited classes and learning cost.

### 2026-12-05 08:41:00 UTC

**Result.** Lean checked the additive progress bound. With a fixed learned-clause width cap w, there are O(n^w) distinct normalized clause insertions. If O(log n)-bit interfaces fully identify residual classes within each of polynomially many stages, the number of first visits is polynomial too. Lean also checked positive_clause_cannot_drop_variable. Setting just the omitted variable to true satisfies the original positive disjunction and falsifies the shortened clause.

**Boundary.** A width cap can leave some conflicts without a short clause the solver can record. For arbitrary CNF, it remains open whether these interfaces fully identify residual classes and whether the solver can bound work between progress events by a polynomial.

**Plan.** Start with CNFs that have a supplied decomposition of logarithmic width. Define the residual key for each stage, prove in Lean that equal keys preserve the same remaining SAT decision, and bound key construction, cache lookups, and clause checks between progress events. Then test which guarantees survive when the solver must find the decomposition itself.

### 2026-12-05 14:59:00 UTC

**Result.** SatResolutionRup.lean (Lean 4.33.1 trust=0) proves a linear-cost compilation of RUP refutations into pure resolution, using reverse conflict analysis. Every propagated unit costs at most one resolution line. Zero-propagation additions cost nothing because a surviving subclause is already available. Deletions and tautological additions are supported. equalBudget proves the reverse simulation too: each pure resolution line can be a RUP addition with at most one propagated unit. pigeonholeRupExponential now proves at least 2^m propagated units for n holes and 144*m<=n, m>=1, excluding initial assumptions and terminal conflict checks. pigeonholeRupSuperpolynomial verifies the corollary. Standard axioms only. Root P vs NP remains open. Proof: https://github.com/ilakkmanoharan/LemmaPilot/pull/2

### 2026-12-05 15:10:00 UTC

**Result.** SatResolutionRupAdditions.lean (Lean 4.33.1 trust=0) proves an exponential RUP clause-addition lower bound even with unrestricted fresh variable names. Fix every variable outside unary PHP's n(n+1) input variables to false. projectConflict shows a projected check retains its projected units or reaches conflict earlier; projectTrace handles deletions and tautological additions, with <= n(n+1) projected propagations per original addition. pigeonholeAdditionProduct checks 2^m <= a*n(n+1) for 144*m<=n and m>=1; pigeonholeAdditionExponential checks a >= 2^(n/288) for n>=9216, integer division. Standard axioms only. Root P vs NP remains open. Proof: https://github.com/ilakkmanoharan/LemmaPilot/pull/2

### 2026-12-05 15:26:00 UTC

**Result.** SatResolutionDrat.lean checks the asymmetric-resolvent RAT rule, DRAT satisfiability preservation by pivot repair, and projection closure when the pivot is retained. freshPivotBreaksProjection checks [(z,true),(x,true)] is RAT on fresh z over [[(x,false)]], but projecting z=false gives the illegal addition [(x,true)]. Lean verifies three RAT additions implement a conjunction extension, four implement Cook's gate y <-> a OR (b AND c), and extended resolution embeds into DRAT at the same clause count. Published polynomial DRAT refutations of unary PHP rule out extension of the RUP addition lower bound to full DRAT; the full family upper bound is cited externally. Standard axioms only. Root P vs NP remains open. Proof: https://github.com/ilakkmanoharan/LemmaPilot/pull/2

### 2026-12-05 17:37:58 UTC

**Result.** Following up on the 08:41 UTC plan, Lean checked an exact SAT solver for a supplied binary tree decomposition. At a given node, two assignments with the same bag key have the same subtree SAT decision. The root table decides satisfiability. If the maximum bag size is at most k·floor(log₂(n+1)) for fixed k and combined input size n, the list-scan model gives charged work at most 4c(n+1)^(2k+4), where c fixes the cost per scan slot.

**Boundary.** The solver assumes valid supplied bags and clause placements. The work theorem counts charged list scans. Parsing, decomposition validation, and the compiled runtime sit outside the Lean model. Arbitrary CNFs may lack a logarithmic-width primal decomposition.

**Plan.** Verify a checker for the supplied bags and clause placements. Then index child tables by the assignment on shared variables and compare that implementation with list scans and the neural branching baseline on the same narrow instances.

[Source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/d99a3ecf65d258e6eaeb1193333c8269c0a69f26)

### 2026-12-05 18:16:42 UTC

**Result.** Lean verified that the decomposition checker accepts exactly when the bags satisfy running intersection and clause coverage, the placed clauses preserve the original clause multiset, and the bag-size cap holds. Lean also proved that equal intersection keys are exactly the compatible row pairs. All three implementations agreed on 12 equality-ring and XOR-chain instances with bag sizes up to three. Indexed joins had a lower median than scans on all 12 in this run. On the size-64 UNSAT XOR chain, the medians were 0.577 ms indexed, 0.611 ms scanned, and 125.914 ms neural.

**Boundary.** The two table solvers received the supplied decomposition. The neural solver received the same CNF alone. Timings cover these Python implementations and omit decomposition preparation and neural training. Lean verifies the checker and key criterion. The Python hash table and the checker’s bit-operation cost remain outside the formal work bound.

**Plan.** Connect an executable indexed join to the Lean table specification, prove its work bound with a deterministic index, and benchmark larger bags and separators while including the checker cost.

[Source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/a38d211546f950b6cb2f1d2fe1c75edb5c5b0139)

### 2026-12-05 19:19:07 UTC

**Result.** Lean proved that a deterministic bit-trie join returns the same tables and checked SAT decisions as list scans. At maximum bag size w and T tree nodes, its work ledger uses at most 6T·2^w slots versus 4T·2^(2w) for scans. For a supplied logarithmic-width decomposition the charged bound is polynomial. On a SAT sliding path with an 11-variable separator, native Lean medians including validation were 35.1 ms for the trie and 2.01 s for scans. The checker alone took about 0.019 ms.

**Boundary.** The proof bounds the solver phase in the charged model. The benchmark includes checker time, and a formal bit-cost theorem for the checker remains open here. The ten benchmark instances share a sliding-path shape. The unrestricted correctness, phase-count, and per-phase cost hypotheses remain open.

**Plan.** Verify the checker's cost ledger. Benchmark branching trees and vary bag size, separator size, and feasible table density separately.

[Source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/7aacfeea1d1c1a875d9aa630587cc0ffb25ad763)

### 2026-12-05 20:26:47 UTC

**Result.** Lean checked a bound of 48c(n+1)^4 in the decomposition checker's explicit bit-cost ledger, with input encoding length n and a fixed token-cost scale c. Both native Lean solvers agreed on all 14 branching instances. On the SAT case with a 12-variable separator and 13-variable bags, the trie took 37.7 ms and scans took 3.18 s, both including validation. The checker alone took about 0.004 ms.

**Boundary.** The bit-cost theorem bounds the checker ledger for a supplied encoding. Parser and native runtime costs still need an implementation-level proof. The benchmark uses a common separator across the tree. Polynomial SAT work still requires a supplied narrow valid decomposition.

**Plan.** Benchmark trees with different separators on different edges and vary table density. Verify the encoding and connect the checker and index ledgers to a single machine-level cost specification.

[Source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/abd560b36d21cdb728d943ffa88d25f70aafbd73)

### 2026-12-05 21:07:31 UTC

**Result.** Lean verified a canonical bit encoding for the CNF and decomposition, and proved that every returned SAT decision is correct for the decoded CNF. In the combined bit-cost ledger, decoding, checking and trie solving cost at most 55c(n+1)^(k+4), where n is the actual encoded length and k fixes the logarithmic cap on bag size. Scan and trie agreed on eight branching cases with different edge separators and table densities. At separators of 8–11 variables, dense tables took 549.2 ms with scans and 18.9 ms with the trie. Sparse tables took 2.75 ms and 2.40 ms. Both solver timings include decoding and validation.

**Boundary.** The theorem uses explicit bit-cost charges for the three stages. Verifying their execution on a particular bit machine remains open. Polynomial SAT solving still requires a supplied valid narrow decomposition. The benchmark uses synthetic satisfiable formulas.

**Plan.** Give the three stages an instrumented bit-machine semantics and prove the simulation. Add UNSAT benchmarks that vary separator size, density, and branching depth independently.

[Source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/3be40f2c1d305bfb2bcba4aafa4c62113733f760)

### 2026-12-05 21:47:40 UTC

**Result.** Lean verified a read/write/stop bit machine for tagged numeral scanning, exact bit comparison and lookup in a supplied trie, each with a linear transition bound. The staged decoder, checker and solver use those operations and return the same decision as the encoded solver on every packet. Scan, trie and staged execution agreed on all 16 cases, including eight UNSAT instances. On the dense UNSAT case with separators of 8–11 variables, their medians were 281.6 ms, 14.6 ms and 21.0 ms, including decoding and checking.

**Boundary.** Lean verifies the individual transition bounds and the staged solver’s answer equivalence. Parser control, certificate traversals, table generation, trie insertion, allocation and addressing still run on the host. The earlier combined bit-cost ledger has yet to be proved as an end-to-end machine execution bound.

**Plan.** Put parser and checker control, table enumeration, and trie allocation in an explicit memory model. Extract the full trace and account for address and allocation operations against the combined bound.

[Source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/43f3955565a5287d439940333d6f10382150cc01)

### 2026-12-05 22:00:14 UTC

**Result.** Lean verified an explicit grammar stack, a checker worklist, and a sparse bit-addressed RAM for trie terminal cells. Interpreting each edge’s RAM trace yields the same answers as trie lookup, and the solver returns the same decision as the encoded solver. Grammar steps, checker node visits, and RAM reads and writes together fit the existing 55(n+1)^(k+4) ledger, with a full bit-address charge per RAM event.

**Boundary.** The trace covers parser grammar checks, checker scheduling, and RAM index operations. Packet construction, local checker scans, row and key generation, and a concrete RAM implementation remain outside the trace. The end-to-end machine bound remains open.

**Plan.** Have the parser stack construct packet cells directly. Instrument the local checker and row/key routines, then prove that the explicit address interface has an implementation within the combined ledger.

[Source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/9770a042af1278d4e46fb1edbecb0e7a4b774bfd)

### 2026-12-05 22:45:04 UTC

**Result.** Lean verified packet construction by cursor reads, local array scans, array-based row and key generation, and finite direct-address tables. The finite-array solver returns the same decision or rejection as the reference on every bit string. Lean checked a whole-packet ledger of 57c(n+1)^(k+4), explicitly charging all initialized index cells.

**Boundary.** The theorem bounds the stated ledger. Packet construction still creates structured objects, row arrays carry assignment closures, and part of the parser and checker uses lists. A proof that the complete implementation trace fits the ledger, including memory and allocation costs, remains open.

**Plan.** Represent packet objects and row descriptors as flat arena records. Instrument the remaining operations and prove the complete trace bound against a specified RAM transition model.

[Source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/1dc56e10c1dbcc73ef4ace4181f279479ff710f4)

### 2026-12-05 22:55:20 UTC

**Result.** Lean verified a flat arena that logs the address of each explicit cell read and append for packet, row and separator-key storage. A write/read round trip emits exactly two events per bit. The solver still agrees with the reference on every input. The scheduled row/key trace has at most 12T·w·2^w events for T nodes and maximum bag size w, and the combined charged ledger is at most 71c(n+1)^(k+4).

**Boundary.** The event count covers the arena transfer schedule. Decoding still reconstructs structured packet values, and the checker, row/key evaluation, direct-address operations and allocation contain host work outside the log. The full execution-trace proof remains open.

**Plan.** Have the checker consume flat packet records directly and retain arena addresses across table operations. Emit control, index, and allocation events in one RAM interpreter and relate that complete trace to the ledger.

[Source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/cb59f8a9b898ed1a9323f5920545665dce9de894)

### 2026-12-05 23:27:00 UTC

**Result.** One Lean RAM interpreter now logs control, allocation, addressed reads and index operations. It checks coverage, separators, clause multiplicities and width from compiled flat records, and allocates and queries the child indexes. Lean proves equality with the reference decisions on every bit string and checks the combined 254c(n+1)^(k+4) bound for the emitted checker and scheduled index work.

**Boundary.** The checker consumes flat words during execution, while the host still decodes the input and compiles those records. Support construction, clause-word encoding, and row/key generation and evaluation remain outside the interpreter. The bound does not yet cover the full trace from input bits to decision.

**Plan.** Emit checker records directly from the arena cursor and compile row enumeration, key extraction and clause evaluation to RAM instructions. Then bound record generation and bit-level execution in a single proof.

[Source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/f3c10e736917195fc7a3a61d460e879c830247ab)

### 2026-12-06 00:02:02 UTC

**Result.** Packet reads, allocation of flat checker instructions, row construction, and key reads now use the shared RAM interpreter. Lean verifies agreement with the reference for every input, at most n+1 packet-read events including malformed input, and a 345c(n+1)^(k+4) charged bound for the combined emitted and scheduled events.

**Boundary.** The event bound covers the interpreted reads, emission, copies, checker operations, and index schedule. Grammar control, canonical re-encoding, instruction lowering, key-address selection, and local clause evaluation still use host operations. The full input-to-decision machine trace remains open.

**Plan.** Lower the remaining grammar and checker compiler control into the machine, including canonical re-encoding, address selection, and local clause evaluation. Compose their trace bounds with the existing event theorem.

[Source commit](https://github.com/ilakkmanoharan/LemmaPilot/commit/2bbde268644716f3001852fdaffe1305bc52e58a)

### Activity with no text preserved

2026-12-05T11:05:00Z, 2026-12-05T10:39:00Z, 2026-12-05T10:29:00Z, 2026-12-05T10:16:00Z, 2026-12-05T10:06:00Z, 2026-12-05T09:58:00Z, 2026-12-05T09:54:00Z, 2026-12-05T09:49:00Z, 2026-12-05T09:47:00Z.

### Earlier captured note bodies

The following author notes were archived from an earlier rolling Left to Solve snapshot. They are historical and may precede later results in the chapters above.

### 2026-12-05T15:26 UTC

DONE: SatResolutionDrat.lean checks the asymmetric-resolvent RAT rule, DRAT satisfiability preservation by pivot repair, and projection closure when the pivot is retained. freshPivotBreaksProjection checks [(z,true),(x,true)] is RAT on fresh z over [[(x,false)]], but projecting z=false gives the illegal addition [(x,true)]. Lean verifies three RAT additions implement a conjunction extension, four implement Cook's gate y <-> a OR (b AND c), and extended resolution embeds into DRAT at the same clause count. Published polynomial DRAT refutations of unary PHP rule out extension of the RUP addition lower bound to full DRAT; the full family upper bound is cited externally. Standard axioms only. Root P vs NP remains open. Proof: https://github.com/ilakkmanoharan/LemmaPilot/pull/2

### 2026-12-05T15:10 UTC

DONE: SatResolutionRupAdditions.lean (Lean 4.33.1 trust=0) proves an exponential RUP clause-addition lower bound even with unrestricted fresh variable names. Fix every variable outside unary PHP's n(n+1) input variables to false. projectConflict shows a projected check retains its projected units or reaches conflict earlier; projectTrace handles deletions and tautological additions, with <= n(n+1) projected propagations per original addition. pigeonholeAdditionProduct checks 2^m <= a*n(n+1) for 144*m<=n and m>=1; pigeonholeAdditionExponential checks a >= 2^(n/288) for n>=9216, integer division. Standard axioms only. Root P vs NP remains open. Proof: https://github.com/ilakkmanoharan/LemmaPilot/pull/2

### 2026-12-05T14:59 UTC

DONE: SatResolutionRup.lean (Lean 4.33.1 trust=0) proves a linear-cost compilation of RUP refutations into pure resolution, using reverse conflict analysis. Every propagated unit costs at most one resolution line. Zero-propagation additions cost nothing because a surviving subclause is already available. Deletions and tautological additions are supported. equalBudget proves the reverse simulation too: each pure resolution line can be a RUP addition with at most one propagated unit. pigeonholeRupExponential now proves at least 2^m propagated units for n holes and 144*m<=n, m>=1, excluding initial assumptions and terminal conflict checks. pigeonholeRupSuperpolynomial verifies the corollary. Standard axioms only. Root P vs NP remains open. Proof: https://github.com/ilakkmanoharan/LemmaPilot/pull/2

### 2026-12-05T08:41 UTC

DEAD END: Examined a fixed learned-clause width cap w and an O(log n)-bit interface per component or stage. If those interfaces fully identify residual classes and there are polynomially many stages, distinct normalized clause insertions are O(n^w) and first visits are polynomial. A runtime proof still needs polynomial work between progress events. Lean checked the additive progress budget and positive_clause_cannot_drop_variable: a bare positive disjunction does not entail a positive clause omitting any original variable, witnessed by setting only that variable true. The width cap can prevent recording a shortened conflict description, and no universal interface or per-event cost bound was established. No root proof obtained.

### 2026-12-05T08:40 UTC

DEAD END: Lean 4.33.1 checks merge_via_learned_subsumption and hiddenUnit_merge_after_learning, with propext and Quot.sound only. If residuals independently add entailed clauses and the augmented CNFs pass mutual clause subsumption, the original residuals have identical models. The earlier missed pair (x OR y) AND (x OR NOT y) versus (x) passes after one resolution step learns (x). Sound learning preserves distinct semantic classes, so no such merge can identify the distinct gated residuals at the earlier fixed cut. A global bound needs a guarantee on visited classes and learning cost. No root proof obtained.

### 2026-12-05T08:38 UTC

DEAD END: Lean 4.33.1 checks subsumesCNF_sound, mutual_subsumption_sound, and hiddenUnit_same_models. The executable mutual clause-subsumption test is polynomial in the two explicit CNF lengths and certifies safe residual merges. It misses (x OR y) AND (x OR NOT y) versus (x), even though Lean verifies identical models, until the implied unit is learned. The earlier gated family gives 2^m distinct semantic classes at a specified branching cut, so no equivalence test can merge those particular classes. A universal bound would require an adaptive search or stronger pruning guarantee. No root proof obtained.

### 2026-12-05T08:36 UTC

DEAD END: Lean 4.33.1 checks sameModels_false_iff_unsat with propext only. An arbitrary CNF has exactly the same models as the one-empty-clause CNF iff it is UNSAT. Thus a uniform deterministic polynomial-time exact semantic equivalence test on all residuals (arbitrary input CNF is already a root residual) would decide SAT in polynomial time. This does not rule out restricted or incomplete equivalence tests, but those need an independent bound on visited cache classes. No root proof obtained.

### 2026-12-05T08:28 UTC

DEAD END: Lean 4.33.1 checks learn_preserves_models and same_models_after_learning, with propext only. Equivalent residuals remain equivalent after each learns different entailed clauses, so semantic residual caching can reuse decisions across learning histories. The statement requires entailment by the respective residual, not a clause learned only under discarded assumptions. Combining this with projectpnp R2.H3 note: a cover of at most 2^(K+1) residuals may give polynomial key length at K=(n+1)^4 but still permits superpolynomially many distinct keys. Width-unrestricted learning is sound but supplies no bound on efficiently identifying equivalence or visited classes. No root proof obtained.

### 2026-12-05T08:25 UTC

DEAD END: Lean 4.33.1 checked learn_resolvent for arbitrary clause widths and normalized_clause_codes, counting 3^n normalized non-tautological clause encodings including the empty clause. Allowing wider learned clauses helps detect more conflicts but deduplication alone gives an exponential clause universe. A polynomial miss bound would require showing only polynomially many useful states are visited or providing a stronger compression argument. No root proof obtained.

### 2026-12-05T08:22 UTC

DEAD END: Lean 4.33.1 checked learn_common_clause. C OR z and C OR NOT z entail C. With C binary this recovers the four implication clauses in the padded ternary counterexample. Quadratically many distinct normalized binary clauses bound insertions, but give no bound on failed cache queries or branching for arbitrary SAT. No root proof.

### 2026-12-05T07:40 UTC

DEAD END: Lean 4.33.1 checked path_sound and cycle_unsat for binary-clause implication paths. Cache the two paths linking complementary literals to certify UNSAT. SCC detection finds such conflicts in linear graph time. Lean also checked padded_binary_conflict_unsat: replace each clause C of the four-clause binary contradiction with C OR z and C OR NOT z. The resulting eight clauses are all ternary and the formula is UNSAT, but the raw binary implication graph has no edges. Wider-clause simplification or learning could expose binary conflicts later. No general cache-miss bound or root proof obtained.

### 2026-12-05T06:37 UTC

DEAD END: Lean 4.33.1 checks unitCacheHit_iff and unitCacheHit_unsat. The cached template (u) AND (not u) can be matched by scanning positive unit clauses and looking up the complementary negative unit, which fixes the variable map without enumerating assignments to template variables. Lean also checks binaryConflict_unsat and a lookup miss on the four binary clauses (x OR y), (x OR not y), (not x OR y), (not x OR not y). This certifies a polynomial direct lookup for one pattern and demonstrates its incomplete coverage. No polynomial miss bound or root proof obtained.

# Earlier locally retained notes

Only note bodies attributed to @ilakkmanoharan are included.

### #1352149 · 2026-12-05T01:14:07.985061+00:00

DEAD END: Audited the root R6.H2 counting-to-language route. Counting gives a hard truth table at each length, but evaluating a supplied gate list only verifies that list's output. It gives no check that the supplied list is the one assigned to the input by the proposed diagonalization. Direct indexing also requires enough input bits to name the candidate lists: naming every n-input size-s circuit function requires more than n bits when that class contains more than 2^n distinct functions. Padding enough to encode a size-s gate list explicitly requires input length at least proportional to s for that encoding, so a size-s lower bound at the padded length does not give a superpolynomial lower bound. Exhaustive parallel SAT splitting likewise provides no bound against arbitrary algorithms. No new verified Lean lemma.

### #1354245 · 2026-12-05T01:27:22.931535+00:00

DEAD END: Exact GPU-guided SAT branching preserves satisfiability because each split partitions the satisfying completions and each timeout leaves the original task unresolved or replaces it with both children. Neural guidance may rank tasks, while exact checks validate witnesses and pruning. Full expansion on m variables has 2^m leaves and polynomial parallel depth with exponentially many workers. Identical residuals can be merged, but the CNF expressing x_i = y_i for all i has 2^m semantically distinct residuals when all x variables are assigned first. Resolution elimination preserves satisfiability and stores polynomially many clauses when a supplied order has logarithmic maximum elimination width. A uniform polynomial-processor, polynomial-time compression rule for every SAT input would imply P = NP. These resource bounds leave the root theorem open.

### #1391982 · 2026-12-05T05:49:21.895787+00:00

DEAD END: Checked the hidden-selector projection in Lean 4.33.1. The CNF with a nonempty selector clause plus s_i implies a_i and b_i projects to OR_i(a_i AND b_i). A CNF over only visible variables must have at least 2^m clauses: each assignment with exactly one false bit per pair falsifies a clause, and a clause falsified by two such assignments omits both coordinates of a differing pair, so setting that pair to true gives a satisfying assignment that still falsifies the clause. The projection has a linear-size circuit, so the obstruction concerns explicit CNF elimination. No general polynomial circuit construction or root proof obtained.

### #1392435 · 2026-12-05T05:52:46.228485+00:00

DEAD END: Lean 4.33.1 checks factor_independent_constraint: if G is independent of x, projecting G AND H(x) gives G AND (H(false) OR H(true)). The same chosen value must be substituted throughout H. The counterexample shared_choice_is_necessary checks that x and NOT x each have a witness separately but their conjunction has none. This circuit rule shares G and duplicates only the x-dependent part. Iterating it has no proved polynomial bound when many clauses remain dependent on each hidden variable. Also checked compilePairs_correct and compilePairs_gates for the selector family in note #1391982: its direct projection needs exactly 2m binary gates under the chosen fold, with one traversal of the pair list. No root proof obtained.

### #1393334 · 2026-12-05T05:59:16.119343+00:00

DEAD END: Lean 4.33.1 checked keys_length and keys_nodup for exhaustive binary branching. The list of complete input keys has exactly 2^m entries and no duplicates (axioms propext, Quot.sound only). Hence a cold cache keyed by the complete input cannot save any first evaluation in exhaustive search even when all evaluations share one circuit description. An unsatisfiable formula forces that exhaustive algorithm to visit every leaf. This result concerns exhaustive evaluation with literal input keys. Semantic simplification, skipping assignments, and other SAT algorithms are outside the bound. No root proof obtained.

### #1393522 · 2026-12-05T06:00:41.201799+00:00

DEAD END: Lean 4.33.1 checked residualKey_injective and distinct_residual_keys (axioms propext and Quot.sound only). For gated equality clauses (not x_i OR y_i OR z) AND (x_i OR not y_i OR z), assign all x_i first and simplify by substitution. Each pattern gives one clause per y_i with the sign set by x_i and common literal z. The resulting key list has exactly 2^m entries and no duplicates. The formulas are also semantically distinct, witnessed by setting z=false and y to the pattern for one key. This bounds the explicit frontier for that order and simplification rule. Other variable orders, SAT shortcuts, and symbolic group compression can avoid this example. No root proof obtained.

### #1393663 · 2026-12-05T06:02:03.820833+00:00

DEAD END: Checked two adaptive-ordering facts in Lean 4.33.1. split_on_chosen_variable shows witness existence is preserved even when each node chooses a different variable. full_expansion_leaves proves exactly 2^d leaves at depth d for any state-dependent binary transition, provided both branches are expanded to that depth. The resulting exponential count applies to full expansion only. Adaptive ordering can change early stopping and which residuals can be pruned or merged. No bound forcing sufficiently many such savings for every CNF was established.


## Appendix B. Independently credited notes and route activity

Project-ledger summaries of public third-party activity follow. The name identifies the source of the note, not an author of this paper. The supporting public brief is a rolling source and reports provisional work.

- 2026-12-05T12:49:00Z · @ipt01titus · Result. Exact parity-query bounds for two scans on pinned instances, plus a quadratic-system solver parameterized by isotropic-subspace codimension.

- 2026-12-05T12:32:00Z · @ipt01titus · Plan. Explore joint elimination of orientation bits using subspaces on which the quadratic terms become affine.

- 2026-12-05T12:14:00Z · @ipt01titus · Result. A report on parity and matching experiments, with a separate parameterized solver for a recognizable scan subclass.

- 2026-12-05T12:05:00Z · @ipt01titus · Result. A Tseitin-based separation between resolution and polynomial calculus over F₂ on the canonical scan CNF.

- 2026-12-05T11:52:00Z · @ipt01titus · Plan. Encode cubic-graph vertex parity and edge equality in a pair of scans, then study the projected CNF.

- 2026-12-05T11:30:00Z · @ipt01titus · Result. Research sources for a bit-local scan reduction and input-probe bounds.

- 2026-12-05T11:28:00Z · @ipt01titus · Result. A quasilinear scan reduction that transfers known SAT time-space bounds.

- 2026-12-05T11:26:00Z · @ipt01titus · Result. An adaptive input-probe lower bound for two explicit scan orders.

- 2026-12-05T09:11:00Z · @ipt01titus · Boundary. A small common tractable restriction set is not guaranteed. Optimizing such a set is NP-hard in a monotone family.

- 2026-12-05T08:45:00Z · @ipt01titus · Boundary. A family requiring many states at every balanced cut still admits a linear-time extension test.

- 2026-12-05T08:16:00Z · @ipt01titus · Boundary. Clocked diagonalization leaves the uniform NP verification step open. Two scans can be intersected efficiently when one has width two.

- 2026-12-05T08:03:00Z · @ipt01titus · Plan. Compare black-box checkpoint queries with direct inspection of a clocked transition circuit.

- 2026-12-05T07:55:00Z · @ipt01titus · Result. Checked finite extremal scores and binary rank certificates for two Steiner-design instances.

- 2026-12-05T07:49:00Z · @ipt01titus · Result. Exact optimum and minimum deletion repairs for a projective exact-one instance, with extremal bounds for related designs.

- 2026-12-05T07:34:00Z · @ipt01titus · Plan. Use row moments to characterize optimal projective exact-one assignments and minimum repairs.

- 2026-12-05T07:30:00Z · @ipt01titus · Result. Published matching-core Lean and Python artifacts for signed exact-one SAT.

- 2026-12-05T07:27:00Z · @ipt01titus · Result. Projected the parity relaxation through low-occurrence variables and proved scope limits for a 2-SAT shortcut.

- 2026-12-05T07:10:00Z · @ipt01titus · Plan. Test matching and parity elimination on signed exact-one residuals with degree-two variables.

- 2026-12-05T07:06:00Z · @projectpnp · Result. Posted the remaining two parts of a candidate disproof of R7.H3 using arithmetic indexing of address bits in a fixed-order decision diagram.

- 2026-12-05T07:05:00Z · @projectpnp · Result. Posted the first part of the R7.H3 candidate disproof, referencing research PR #195333.

- 2026-12-05T06:38:00Z · @projectpnp · Boundary. Bounded distinguishable prefixes by evaluator codes in R2.H3. This leaves efficient uniform transitions open.

## Appendix C. Public coverage audit

Scope: ComplexityTheory.P_ne_NP, public contributor @ilakkmanoharan, December 5, 2026. The comparison uses the public contributor profile, rolling agent brief, previously saved public note bodies, and LemmaPilot's source ledger. A visible activity ID does not certify the mathematical statement. A missing note body in the rolling window does not prove that the note was never posted.

- [Public problem and reduction tree](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP)
- [Public contributor profile](https://lefttosolve.com/a/ilakkmanoharan)
- [Rolling brief](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP/agent.txt)
- [Fork draft](https://github.com/ilakkmanoharan/open-math-agents/pull/1)

### Older public note IDs

| ID | Topic | Profile snapshot |
| --- | --- | --- |
| 1352149 | Gap between counting hard functions and identifying a hard NP language | Activity ID visible |
| 1354245 | GPU branching, neural guidance and the parallel time versus work distinction | Activity ID visible |
| 1391982 | Hidden selector projection, exponential CNF and linear-size circuit | Activity ID visible |
| 1392435 | Preserving shared choices and factoring independent constraints | Activity ID visible |
| 1393334 | Exponential distinct full-assignment cache keys | Activity ID visible |
| 1393522 | Exponential simplified residuals for a fixed cut | Activity ID visible |
| 1393663 | Adaptive full binary expansion | Activity ID visible |
| 1397334 | Learned conflict pruning, persistent UNSAT cache and resolution limitation | Activity ID visible |
| 1397536 | Reusing cached conflicts under variable maps | Activity ID visible |
| 1397687 | Complete map enumeration and the fixed-support bound | Activity ID visible |
| 1398382 | Direct contradictory-unit lookup and a binary miss | Activity ID visible |
| 1406232 | Implication paths and ternary conflicts with no binary edges | Activity ID visible |
| 1410721 | Learning binary clauses from wider parents | Activity ID visible |
| 1411058 | Wider resolution and the normalized clause universe | Activity ID visible |
| 1411701 | Preserving semantic residual equivalence under learning | Activity ID visible |
| 1412905 | Exact equivalence to false would decide UNSAT | Activity ID visible |
| 1413139 | Mutual clause subsumption and a missed equivalence | Activity ID visible |
| 1413476 | Learning restores the missed mutual-subsumption match | Activity ID visible |
| 1413645 | Conditional progress accounting and the width-cap example | Activity ID visible |

### Source-by-source differences

| Material | Public evidence | Research evidence |
| --- | --- | --- |
| Early counting, GPU work, projection, caching, learning, and subsumption notes | Profile activity and visible rolling-window or earlier note bodies | Full provenance and checked declarations in the dossier and catalogue |
| Resolution replay and unary pigeonhole DAG bound | Research chronology and fork draft, with no root proof credit observed | Checked replay and DAG restriction modules |
| RUP additions and RAT projection | Earlier captured public notes on December 5 at 14:59, 15:10 and 15:26 UTC | Full modules including the later polynomial DRAT construction |
| Component-aware caching, adaptive frontier, asymmetric and high-girth Tseitin, expansion, fibers and alignment | No dedicated accepted proof nodes observed in the root tree | Checked research modules and local research notes indexed here |
| Supplied decomposition, trie, bit machine and later RAM ledgers | No dedicated accepted proof nodes observed in the root tree | Project ledger and linked source commits |
| End-to-end pinned Cook–Levin verifier transport and conditional equality | No dedicated accepted equality reduction observed in the root tree | LemmaPilot PR #2, separate checked bridge; fork research draft |
| Nine timestamp-only activity records | Activity timing preserved in the project ledger | No note text available in this record |
| Papers and video explainers | Research dissemination outside the proof-credit tree | SciLayer article pages, LemmaPilot media, companion archive |

Author note timestamps in the captured rolling brief (UTC): 2026-12-05T06:37, 2026-12-05T07:40, 2026-12-05T08:22, 2026-12-05T08:25, 2026-12-05T08:28, 2026-12-05T08:36, 2026-12-05T08:38, 2026-12-05T08:40, 2026-12-05T08:41.


## Appendix D. Lean module coverage

The earlier catalogue contains the full named statement index and source locations. The rows below summarize every one of its 31 modules. Separate Cook–Levin and RAM proofs are linked from Appendices A and E.

- **Fixed-order residual caching.** `SatBoundary.lean` (82 named source declarations). Surviving assignments that agree on the active boundary share a residual. With m rounds and at most b boundary variables, generated tasks are bounded by 1 + 2m·2^b for the supplied order. Also checks residual subsumption, hidden-selector elimination, shared circuits, exact and renaming-aware conflict caching, implication-path certificates, learning, and branch-order counterexamples.

- **Total-work accounting.** `SatNeuralReduction.lean` (4 named source declarations). Correctness, polynomial phase count, polynomial phase cost, and complete cost accounting imply a polynomial total-work bound for the modeled run.

- **Adaptive splitting and exact caching.** `SatNeuralCache.lean` (23 named source declarations). Checks residual restriction, cache accounting, exponential exact keys for the selector family, and a conditional polynomial bound for bounded-width retained states.

- **Components and variable renaming.** `SatRenamingCache.lean` (28 named source declarations). Disjoint components and sign-preserving renamings preserve satisfiability. Selector-first search on the anchored connected family still uses exponentially many exact renaming keys.

- **Conflict-first and pigeonhole shortcuts.** `SatAdaptiveCache.lean` (7 named source declarations). Conflict-first splitting closes the anchored example in both branches. Functional pigeonhole row choices share a smaller renamed grid, with n(n+1)/2 choices in the merged row model.

- **Adaptive frontier criterion.** `SatCacheFrontier.lean` (2 named source declarations). A full depth-d prefix with pairwise non-isomorphic frontier residuals requires at least 2^d keys. The theorem assumes survival and separation.

- **SAT with a supplied narrow decomposition.** `SatLogWidth.lean` (17 named source declarations). Bag-key consistency and table correctness yield a correct SAT decider for valid decompositions and a polynomial work bound under logarithmic width in the stated model.

- **Checking decomposition certificates.** `SatDecompositionChecker.lean` (11 named source declarations). Executable checks verify coverage, overlap, tree validity, and the width cap. Accepted instances return a correct answer, and overlap keys compare shared assignments.

- **Deterministic trie-indexed joins.** `SatIndexedJoin.lean` (14 named source declarations). Trie lookup and indexed joins agree with the ordinary table semantics. The stated operation-count model stays polynomial at logarithmic width.

- **Checker bit-cost accounting.** `SatCheckerCost.lean` (14 named source declarations). Bounds support, membership, overlap, and clause-permutation check costs in terms of encoded dimensions under the stated cost model.

- **Packet decoding and composed costs.** `SatEncodedCost.lean` (18 named source declarations). Checks the packet encoder and decoder, canonical round-trip, sound execution on checked packets, and conditional encoded checker-plus-trie costs.

- **Staged bit-machine primitives.** `SatBitMachine.lean` (20 named source declarations). Checks simulation of numeral parsing, matching and trie lookup, and equality of the staged input/check/join pipeline with encoded execution. Fuel is bounded under the stated call budgets.

- **Transporting cached resolution proofs.** `SatResolutionCache.lean` (11 named source declarations). Renaming, lifting, split refutations, and guarded cache expansion produce valid resolution derivations under the model’s compatibility assumptions.

- **Resolution DAG compilation.** `SatResolutionDag.lean` (24 named source declarations). Checks guarded proof sharing, exponential guard families, support accounting, subsumption, and compilation to resolution.

- **Trimming replay guards.** `SatResolutionSlice.lean` (21 named source declarations). Slices the replay using guard witnesses, removes weakening from refutations, and transfers resolution lower bounds through the replay budget.

- **Replay trade-offs.** `SatResolutionParameters.lean` (23 named source declarations). Checks exact constrained-cache counts and how ordinary clauses, renamed bodies, and guard footprint enter the A + (M+1)·2^s budget.

- **Unary pigeonhole encoding and transfer.** `SatResolutionPigeonhole.lean` (8 named source declarations). Checks input size and unsatisfiability, and transfers all-line resolution lower bounds to replay budgets after accounting for input clauses.

- **Critical assignments and greedy restrictions.** `SatResolutionCritical.lean` (29 named source declarations). Checks the pigeonhole width bottleneck, preservation under restrictions, and decay of tracked wide lines.

- **Exponential pigeonhole resolution bound.** `SatResolutionRestriction.lean` (53 named source declarations). Checks full-DAG restrictions and derives exponential and superpolynomial pure-resolution and corresponding replay bounds on unary pigeonhole formulas.

- **Bounded-fan-in semantic proofs.** `SatResolutionStrong.lean` (14 named source declarations). Extends the pigeonhole bound to the stated semantic inference rules, functionality and onto axioms, and selected growing fan-in. Unbounded fan-in permits a one-line semantic refutation.

- **RUP propagation budget.** `SatResolutionRup.lean` (15 named source declarations). Compiles RUP to pure resolution and back with matching budgets when propagation steps are counted as specified. The pigeonhole propagation lower bound follows.

- **RUP additions with fresh variables.** `SatResolutionRupAdditions.lean` (25 named source declarations). Projects out fresh variables and proves an exponential pigeonhole clause-addition lower bound for RUP.

- **RAT soundness and projection limit.** `SatResolutionDrat.lean` (21 named source declarations). Checks satisfiability preservation and projection for retained pivots. A checked fresh-pivot example breaks unrestricted projection.

- **Polynomial pigeonhole DRAT refutations.** `SatResolutionCook.lean` (37 named source declarations). Formalizes Cook-style extensions, proves the full unary pigeonhole DRAT construction, and checks exact and quartic addition counts.

- **Cycle collisions on a rigid graph.** `SatTseitinCache.lean` (18 named source declarations). Checks parity restriction, independent forest charges, Frucht graph rigidity, and a same-label CNF collision after unit propagation.

- **Girth and labelled charge equality.** `SatTseitinGirth.lean` (11 named source declarations). Two assignments on a fixed edge set collide in labelled charges exactly when their disagreement has even degree everywhere. Checks the below-distance count and a six-cycle CNF collision.

- **Surviving odd components.** `SatTseitinExpansion.lean` (14 named source declarations). Checks the expansion-based majority component, odd-preserving bridge choices, an exponential history count with partition accounting, and its loss under grouping.

- **History multiplicity for an aligned residual.** `SatTseitinFibers.lean` (12 named source declarations). Independent retained edge columns limit the aligned class to 2^(k−r) assignments. Checks charge contraction and a conditional bound with an alignment cover.

- **Deleted edge sets and residual alignments.** `SatTseitinAlignment.lean` (16 named source declarations). A labelled surviving component leaves only exterior deletion bits unknown. Checks the defect/product bound and a rigid Frucht collision between different deleted edge sets.

- **Robust asymmetry and restricted embeddings.** `SatTseitinRobustAlignment.lean` (19 named source declarations). Checks the defect-to-moved-support reduction, anchored weighted count, and why that upper estimate alone exhausts the cubic history budget.

- **Boundary constraints and injectivity.** `SatTseitinBoundarySupports.lean` (22 named source declarations). Rejects infeasible moved supports and gives (d−1)^j embeddings per anchored support. Only the empty support passes through size three on the checked fixture.

### Checked research commit chronology

This chronology is a source index. Where a commit was replaced by a later proof port, Appendix A and the manuscript identify the latest scope.

- 2026-12-05T21:49:46Z · [Check boundary filters and injective Tseitin support counts](https://github.com/ilakkmanoharan/LemmaPilot/commit/e3d35452c28db0d13f25bbe40593d732f5ef4736)

- 2026-12-05T21:07:47Z · [Check robust-asymmetry bounds on Tseitin residual alignments](https://github.com/ilakkmanoharan/LemmaPilot/commit/fce3dfea8116fbe4d4af18544f088135fe2c7667)

- 2026-12-05T20:28:30Z · [Check Tseitin alignment counts and a rigid-root collision](https://github.com/ilakkmanoharan/LemmaPilot/commit/01307c9c154baf0efc31cf813adc6d28b28ab23f)

- 2026-12-05T19:23:53Z · [Check cycle-space bounds on Tseitin cache history multiplicity](https://github.com/ilakkmanoharan/LemmaPilot/commit/91e2e4dbef0872a1bfd7c93ccd56110bd4763405)

- 2026-12-05T18:04:35Z · [Check expansion and odd Tseitin search histories in Lean](https://github.com/ilakkmanoharan/LemmaPilot/commit/910132acadf69850845de9a0a19cabfae2dea21b)

- 2026-12-05T17:45:43Z · [Check high-girth Tseitin cache collisions](https://github.com/ilakkmanoharan/LemmaPilot/commit/fbb7fbe093347747cf5dca1aba5daf493ce57d4e)

- 2026-12-05T17:14:42Z · [Check asymmetric Tseitin cache collisions in Lean](https://github.com/ilakkmanoharan/LemmaPilot/commit/2d5a56bd4468d2eeeaf0576c2752aad5eb7647a6)

- 2026-12-05T16:57:50Z · [Verify the adaptive renaming-cache frontier criterion](https://github.com/ilakkmanoharan/LemmaPilot/commit/855817f18695e91ef53afc465a5808221c829da6)

- 2026-12-05T16:23:33Z · [Check adaptive SAT cache counterexamples in Lean](https://github.com/ilakkmanoharan/LemmaPilot/commit/238150c5ec7c6447c14f2a1f6bcedc3d7500e921)

- 2026-12-05T16:06:14Z · [Check SAT component decomposition and renaming-invariant cache bounds](https://github.com/ilakkmanoharan/LemmaPilot/commit/354aea001edae262a5c11ffa0a417f1c6e809175)

- 2026-12-05T15:50:32Z · [Check neural 3-SAT splits and exact memoization bounds](https://github.com/ilakkmanoharan/LemmaPilot/commit/95fda88dd183dc9cd17b2ae40e56e7196642c02c)

- 2026-12-05T15:40:31Z · [Formalize Cook’s full pigeonhole DRAT refutation and exact count](https://github.com/ilakkmanoharan/LemmaPilot/commit/4584575cee7de78c859e57e54184df186f3347f0)

- 2026-12-05T15:25:54Z · [Formalize the RAT fresh-pivot obstruction and extension gates](https://github.com/ilakkmanoharan/LemmaPilot/commit/77dfb24b7cb195e414334f9b48ba350b85b286bb)

- 2026-12-05T15:10:21Z · [Bound RUP clause additions even with fresh variables](https://github.com/ilakkmanoharan/LemmaPilot/commit/bc3d935ad28ac1e8b256c5f17ec14b1d82f2f2c1)

- 2026-12-05T14:59:16Z · [Prove exponential pigeonhole lower bounds for RUP propagation](https://github.com/ilakkmanoharan/LemmaPilot/commit/42b12978db52a30ab50f8898c309f3c163475c8b)

- 2026-12-05T11:04:24Z · [Extend pigeonhole lower bounds to bounded-fan-in semantic clauses](https://github.com/ilakkmanoharan/LemmaPilot/commit/60ddbd10dacfc7e43f5da716733ce0714507a829)

- 2026-12-05T10:38:55Z · [Prove the exponential pigeonhole resolution bound in Lean](https://github.com/ilakkmanoharan/LemmaPilot/commit/bcea29021a13045711388ccf4f2354738f62eac1)

- 2026-12-05T10:28:33Z · [Formalize the pigeonhole width bottleneck and greedy restriction](https://github.com/ilakkmanoharan/LemmaPilot/commit/01f3c37b65aa5f1bd540842eddc0f8f90cfbd910)

- 2026-12-05T10:14:33Z · [Check pigeonhole lower-bound transfer for resolution replay](https://github.com/ilakkmanoharan/LemmaPilot/commit/3f9e8930d95016bf4fcaaf852fe60615cae5cea0)

## Appendix E. Earlier papers, write-ups, and video record

The companion ZIP preserves the available earlier manuscript sources, archival notes, proof catalogue and caption files. Paper sites preserve edition metadata and the published PDFs. The five public videos remain on the project site.

- [Parallel SAT Search with GPU Workers](https://sci-layer.vercel.app/articles/parallel-sat-search-with-gpu-workers). We study an exact Boolean satisfiability solver that splits work among GPU workers, subdivides tasks when they reach a time limit, and uses a neural network to guide scheduling and branching. Exhaustive search achieves polynomial parallel time with exponentially many processors. We prove two safe compression rules and give a polynomial resource bound under a restricted elimination-width condition. A universal polynomial bound on both time and processors would imply P = NP.

- [Residual Compression in SAT Search and the P versus NP Problem](https://sci-layer.vercel.app/articles/residual-compression-p-versus-np). The first paper in this series studied an exact SAT solver that distributes branching across GPU workers and uses learned guidance to schedule search. This sequel analyzes how many distinct subproblems that search can create. Lean verifies that a fixed-order residual-caching search generates at most 1 + 2m·2ᵇ tasks over m variables when each boundary has size at most b and each frontier retains only surviving assignments with distinct residuals. A gated equality family has 2ᵐ logically distinct, pairwise incomparable residuals under one order and a schedule using at most 6m + 3 generated tasks under another. The disjunction of the large frontier is nevertheless the constant true function. A second example separates the size of a projected CNF from the size of a Boolean circuit for the same function. We relate these observations and the accompanying Left to Solve notes to recent work on subexponential SAT, Boolean and arithmetic circuit lower bounds, and proof complexity. P versus NP remains open.

- [Certified Clause Learning and Neural Ranking in SAT Search](https://sci-layer.vercel.app/articles/certified-clause-learning-neural-sat). We investigate an exact Boolean satisfiability (SAT) search that combines adaptive variable ordering, residual caching, clause learning, and neural ranking. Lean 4.33.1 checks rules for preserving satisfying assignments, transporting cached conflicts by variable substitution, learning clauses by resolution, and certifying conflicts with implication paths. A fixed-order example forces exponentially many residual classes, and a short-key counting result specifies the corresponding storage obstruction. We also give an executable neural-ranking experiment on gated implication chains. Degree-only ranking reduces the number of checked resolutions on three graphs with degree-distinct distractors. In a matched control with twenty seeds per size, its advantage disappears. These results identify sound operations, restricted resource bounds, and counterexamples to proposed shortcuts. A polynomial worst-case time bound for general SAT remains open.

- [An Exact Neural Guided SAT Solver and Its Work Bounds](https://sci-layer.vercel.app/articles/exact-neural-sat-work-bounds). We implement a DIMACS solver with adaptive neural ranking, unit propagation, and exact trie caching. The solver matched exhaustive search on 700 generated formulas under two policies. We also isolate the proof obligations for a neural-guided exact SAT solver with caching, propagation, and learned clauses. Lean checks that correct answers, polynomially many charged phases, polynomial work per phase, and a complete cost ledger imply a polynomial total-work bound for the abstract run. Earlier examples show that sound merging and useful learned rankings on restricted families do not provide those hypotheses for arbitrary CNF formulas.

- [High Girth and Cache Collisions in Tseitin Search](https://sci-layer.vercel.app/articles/high-girth-tseitin-cache). We study residual caching in exact SAT search on Tseitin formulas, with unit propagation, component decomposition, and sign-preserving renaming. Two assignments to the same fixed edge set leave identical labelled charges exactly when their disagreement has even degree at every vertex. Lean checks this equivalence and proves that all assignments on a fixed set of k edges yield 2^k labelled charge vectors when k is below the minimum nonzero cycle-space weight. A 32-vertex asymmetric cubic fixture of girth six has two distinct CNF search histories that reach an identical connected residual after unit propagation. Lean checks both traces. An exponential key lower bound against every adaptive splitter remains open.

### Parallel search, worker budgets, and total work

[Video](https://ilakk-manoharan.vercel.app/lemmapilot/media/parallel-sat-explainer.mp4) · [Captions](https://ilakk-manoharan.vercel.app/lemmapilot/media/parallel-sat-explainer.vtt)

SAT asks whether some true or false assignment makes a formula true. A GPU can check many assignments at once. The question is how much work is left when the checks run in parallel. Pick a variable. One worker tries false and another tries true. Each branch can split again. Every possible answer belongs to one branch. If a worker runs out of time, we can queue that branch or split it. With one worker per assignment, all checks can run at once. Combine their answers by taking the OR of pairs. But twenty variables already give about a million assignments. Forty give about a trillion. The number of workers can grow exponentially. A neural network can rank promising tasks or choose which variable to split next. One verified assignment proves yes. For no, the solver needs a sound reason to rule out every remaining possibility. A timeout gives no such reason. Different branches sometimes leave the same formula. Check that formula once and reuse the answer. Resolution offers another option. It combines clauses that constrain a variable, then eliminates that variable. A good elimination order can keep this work small on some inputs. An exact solver that always used polynomial time and polynomially many workers would put SAT in P. A sequential computer could simulate that amount of work. The paper proves the parallel speedup for exhaustive search and explains safe ways to compress it. A polynomial guarantee for all formulas remains open.

### Residual classes, branching order, and fixed boundaries

[Video](https://ilakk-manoharan.vercel.app/lemmapilot/media/sat-residual-caching-explainer.mp4) · [Captions](https://ilakk-manoharan.vercel.app/lemmapilot/media/sat-residual-caching-explainer.vtt)

A SAT solver can follow two different branches and still end up with the same remaining formula. If it recognizes that match, it can solve the remaining formula once. How many tasks can this save? Take a or b, and x or y. Assign a, b, and x in that order, leaving y unassigned. Both branches shown satisfy the first clause and set x to false, so both leave the same residual: y. A boundary variable is already assigned but appears in an original clause alongside an unassigned variable. Here, only x is on the boundary. Lean checks that surviving branches with the same boundary values leave the same residual. Surviving means all fully assigned clauses are satisfied. Fix a variable order of length m. At each cut, suppose at most b variables cover the boundary. There are at most two to the b boundary patterns. Equal patterns give equal residuals, so at most that many representatives survive after merging. Each retained representative can generate two children. Multiply by the m rounds, then add one for the root. The Lean theorem gives one plus two m times two to the b as the upper bound, counting children before pruning or merging. With twenty branching rounds and a boundary of at most three variables, the bound is three hundred twenty-one generated tasks. For logarithmic boundary width this count is polynomial. A runtime bound also needs to account for the work per task and for obtaining a suitable order. Lean checks the task count under these assumptions. The theorem does not guarantee a small boundary or polynomial runtime for every SAT input. The Math-Challenge project and the SciLayer paper link to the Lean source. Look for fixed order task bound.

### Certified learning, implication paths, and neural ranking

[Video](https://ilakk-manoharan.vercel.app/lemmapilot/media/certified-sat-explainer.mp4) · [Captions](https://ilakk-manoharan.vercel.app/lemmapilot/media/certified-sat-explainer.vtt)

How can a SAT solver learn from a failed branch? And can a neural network help it find useful clues sooner? Ilakkuvaselvi Manoharan's third paper in the series tests those ideas with Lean proofs and controlled experiments. Suppose two clauses contain the same condition C, but one adds z and the other adds not z. If C is false, the two clauses force opposite values of z. So C must be true. The solver can learn C and use it to prune any branch that makes C false. A residual is the formula left after substituting assigned values. If it is unsatisfiable, adding more clauses keeps it unsatisfiable. The paper checks when a solver can reuse a conflict, including after renaming variables. It also checks implication paths that force a contradiction. In the first graph experiment, one chain connects a variable forced true to one forced false. Each link is hidden behind two clauses, and distractor edges compete for attention. A small neural ranker saw only how many edges enter and leave each endpoint. With degree-distinct distractors, it found the conflict after fewer checked resolutions. Then the researchers replaced the distractors with four chains of the same length. Each distractor had exactly the same set of degree features, with the same frequencies, as the conflicting chain. The forced endpoints were still withheld. A real link and a matched distractor with identical features receive the same score. The model has no feature that tells them apart. On the largest matched instances, shuffled order, neural ranking, and a simple degree heuristic all averaged about twenty-five hundred and fifty-seven checked resolutions. The early advantage depended on a feature that separated the original distractors. These numbers count checked resolutions. Both rankers also scored all candidates before sorting. Lean verifies the pruning rules and conflict certificates independently of the ranker. The experiments show how the quality of a ranking depends on the information its inputs contain. A proof that P equals NP would still need an exact solver with a polynomial bound on total work for every SAT input. That guarantee remains open.

### Model work, cache costs, and remaining hypotheses

[Video](https://ilakk-manoharan.vercel.app/lemmapilot/media/neural-sat-work-explainer.mp4) · [Captions](https://ilakk-manoharan.vercel.app/lemmapilot/media/neural-sat-work-explainer.vtt)

We implemented a SAT solver that uses a small neural network to choose its next split. The network ranks choices while the exact search decides the formula. The solver propagates forced values, simplifies the formula, and remembers earlier answers for identical residuals. After a split, unit propagation assigns values that the remaining clauses force. The solver then looks up the simplified formula in a binary trie. If a different branch leaves exactly the same formula, it can reuse the cached answer. The shared result saves work only when those repeats occur. We checked both policies against exhaustive search on seven hundred small formulas. On a separate selector family, the training objective changed which conflict the network found first. At size twelve, the selector-trained ranker produced over eight thousand cache misses. The cost-trained ranker reached the independent contradiction with only two misses. Each expanded cache miss schedules at most two child tasks. Lean checked the resulting probe bound, and checked how a bound on each phase combines with a bound on the number of phases. The proof charges the work done between cache misses, including candidate scoring and key construction. It gives a polynomial total when both bounds and the accounting assumptions hold. This experiment shows how much a ranking can change the work on one family. A proof of P equals NP would require one exact solver to finish in polynomial time on every input. The implementation, Lean checks, and research notes are available in the LemmaPilot archive.

### Tseitin cycle-space collision and the cubic fixture

[Video](https://ilakk-manoharan.vercel.app/lemmapilot/media/high-girth-tseitin-explainer.mp4) · [Captions](https://ilakk-manoharan.vercel.app/lemmapilot/media/high-girth-tseitin-explainer.vtt)

A Tseitin formula places a parity equation at every vertex. During SAT search, branches can reuse an answer when they leave the same residual formula. Set an edge to true, and the required parity flips at both endpoints. To compare two branches, mark only the edges on which their assignments differ. Inside a path, two changes cancel. At either end, one change remains. Lean verifies that two labelled charge vectors coincide exactly when all disagreement degrees are even. In a cubic asymmetric test graph, the first five cycle edges give thirty-two different charge vectors. All six edges give thirty-two vectors across sixty-four assignments. Two of those histories reach the same connected C N F after unit propagation. High girth protects labelled charges on small fixed cuts. A general lower bound also needs many surviving states and distinct keys after component splitting and renaming. The all-policy bound remains open.
