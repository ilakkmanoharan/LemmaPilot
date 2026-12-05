# Lean-verified P versus NP research

Lean 4.33.1 checked **31 modules** with trust level zero.
This index links **616 source-authored named theorems** and **17 checked examples**.
The dependency audit inspected **1831 theorem constants**, including generated helpers.

The work covers restricted SAT solvers, proof systems, and cache models.
P versus NP remains open.

## Reproduce

From this directory, with Lean 4.33.1 on PATH:

```sh
LEMMAPILOT_AUDIT_INVENTORY=/tmp/lemmapilot-theorems.tsv sh check.sh
python3 catalogue.py /tmp/lemmapilot-theorems.tsv --check
```

The audit rejects dependencies outside the allowed standard axioms.
The per-theorem dependencies are recorded in [the JSON index](verified-results.json).
Remove `--check` to regenerate the catalogue after rechecking a later revision.

The decomposition and bit-machine modules are from the earlier checked SAT branches.
The fixed-order and neural-accounting modules are from the companion SAT research archive.
Runtime measurements from Python and Lean benchmark programs are reported separately and are not theorem claims.

## Search and certified solvers

### Fixed-order residual caching

[SatBoundary.lean](SatBoundary.lean)

Surviving assignments that agree on the active boundary share a residual. With m rounds and at most b boundary variables, generated tasks are bounded by 1 + 2m·2^b for the supplied order. Also checks residual subsumption, hidden-selector elimination, shared circuits, exact and renaming-aware conflict caching, implication-path certificates, learning, and branch-order counterexamples.

<details>
<summary>82 source declarations</summary>

- [`SatBoundary.filterMap_eq_of_agree`](SatBoundary.lean#L26)
- [`SatBoundary.any_eq_of_agree`](SatBoundary.lean#L36)
- [`SatBoundary.residual_eq_of_agree_on_boundary`](SatBoundary.lean#L48)
- [`SatBoundary.SharedVariableExample.z_true`](SatBoundary.lean#L97)
- [`SatBoundary.SharedVariableExample.z_false`](SatBoundary.lean#L100)
- [`SatBoundary.SharedVariableExample.x_false`](SatBoundary.lean#L104)
- [`SatBoundary.SharedVariableExample.x_true`](SatBoundary.lean#L108)
- [`SatBoundary.SharedVariableExample.matching_pair_merges`](SatBoundary.lean#L112)
- [`SatBoundary.SharedVariableExample.mismatching_pair_is_contradictory`](SatBoundary.lean#L116)
- [`SatBoundary.SharedVariableFamily.pair_vars`](SatBoundary.lean#L138)
- [`SatBoundary.SharedVariableFamily.restrict_none_assigned`](SatBoundary.lean#L152)
- [`SatBoundary.SharedVariableFamily.filterMap_eq_self`](SatBoundary.lean#L166)
- [`SatBoundary.SharedVariableFamily.ungate`](SatBoundary.lean#L173)
- [`SatBoundary.SharedVariableFamily.pair_step`](SatBoundary.lean#L201)
- [`SatBoundary.SharedVariableFamily.total_tasks`](SatBoundary.lean#L225)
- [`SatBoundary.ResidualSubsumption.entails_of_clause_subsumption`](SatBoundary.lean#L244)
- [`SatBoundary.ResidualSubsumption.discard_entailed_branch`](SatBoundary.lean#L253)
- [`SatBoundary.ResidualSubsumption.patterns_eq_of_entails`](SatBoundary.lean#L276)
- [`SatBoundary.SharedCircuits.factor_shared_guard`](SatBoundary.lean#L291)
- [`SatBoundary.SharedCircuits.gated_group_is_true`](SatBoundary.lean#L304)
- [`SatBoundary.SharedCircuits.split_bool`](SatBoundary.lean#L313)
- [`SatBoundary.HiddenSelectors.eliminate_selectors`](SatBoundary.lean#L333)
- [`SatBoundary.HiddenSelectors.compilePairs_correct`](SatBoundary.lean#L375)
- [`SatBoundary.HiddenSelectors.compilePairs_gates`](SatBoundary.lean#L384)
- [`SatBoundary.SharedCircuits.factor_independent_constraint`](SatBoundary.lean#L402)
- [`SatBoundary.SharedCircuits.shared_choice_is_necessary`](SatBoundary.lean#L411)
- [`SatBoundary.SharedCircuits.one_value_for_both_iff`](SatBoundary.lean#L428)
- [`SatBoundary.SharedCircuits.input_cannot_share_both_values`](SatBoundary.lean#L437)
- [`SatBoundary.InputCache.keys_length`](SatBoundary.lean#L455)
- [`SatBoundary.InputCache.keys_nodup`](SatBoundary.lean#L460)
- [`SatBoundary.ResidualCache.residualKey_injective`](SatBoundary.lean#L484)
- [`SatBoundary.ResidualCache.distinct_residual_keys`](SatBoundary.lean#L495)
- [`SatBoundary.AdaptiveOrdering.full_expansion_leaves`](SatBoundary.lean#L518)
- [`SatBoundary.AdaptiveOrdering.split_on_chosen_variable`](SatBoundary.lean#L526)
- [`SatBoundary.ConflictCaching.prune_by_learned_clause`](SatBoundary.lean#L552)
- [`SatBoundary.ConflictCaching.cached_unsat_after_learning`](SatBoundary.lean#L564)
- [`SatBoundary.ConflictCaching.satisfies_rename_iff`](SatBoundary.lean#L583)
- [`SatBoundary.ConflictCaching.prune_by_renamed_cache`](SatBoundary.lean#L600)
- [`SatBoundary.ConflictCaching.mem_mapImages`](SatBoundary.lean#L622)
- [`SatBoundary.ConflictCaching.length_flatMap_constant`](SatBoundary.lean#L630)
- [`SatBoundary.ConflictCaching.mapImages_length`](SatBoundary.lean#L638)
- [`SatBoundary.ConflictCaching.unitCacheHit_iff`](SatBoundary.lean#L663)
- [`SatBoundary.ConflictCaching.unitCacheHit_unsat`](SatBoundary.lean#L683)
- [`example : unitCacheHit binaryConflict = false`](SatBoundary.lean#L705)
- [`SatBoundary.ConflictCaching.binaryConflict_unsat`](SatBoundary.lean#L707)
- [`SatBoundary.ImplicationCache.path_sound`](SatBoundary.lean#L733)
- [`SatBoundary.ImplicationCache.cycle_unsat`](SatBoundary.lean#L748)
- [`SatBoundary.ImplicationCache.padded_binary_conflict_unsat`](SatBoundary.lean#L759)
- [`SatBoundary.ImplicationCache.learn_common_clause`](SatBoundary.lean#L791)
- [`SatBoundary.ImplicationCache.learn_resolvent`](SatBoundary.lean#L818)
- [`SatBoundary.ImplicationCache.normalized_clause_codes`](SatBoundary.lean#L839)
- [`SatBoundary.ConflictCaching.learn_preserves_models`](SatBoundary.lean#L856)
- [`SatBoundary.ConflictCaching.same_models_after_learning`](SatBoundary.lean#L870)
- [`SatBoundary.ConflictCaching.sameModels_false_iff_unsat`](SatBoundary.lean#L887)
- [`SatBoundary.ConflictCaching.subsumesCNF_sound`](SatBoundary.lean#L911)
- [`SatBoundary.ConflictCaching.mutual_subsumption_sound`](SatBoundary.lean#L919)
- [`SatBoundary.ConflictCaching.hiddenUnit_same_models`](SatBoundary.lean#L927)
- [`example : subsumesCNF hiddenUnit forcedUnit = false`](SatBoundary.lean#L933)
- [`SatBoundary.ConflictCaching.merge_via_learned_subsumption`](SatBoundary.lean#L945)
- [`SatBoundary.ConflictCaching.hiddenUnit_merge_after_learning`](SatBoundary.lean#L954)
- [`SatBoundary.ConflictCaching.positive_clause_cannot_drop_variable`](SatBoundary.lean#L973)
- [`SatBoundary.ConflictCaching.distinct_progress_budget`](SatBoundary.lean#L992)
- [`SatBoundary.InputCache.mem_keys_iff`](SatBoundary.lean#L1004)
- [`SatBoundary.InputCache.fixed_key_width_lower_bound`](SatBoundary.lean#L1016)
- [`SatBoundary.AdaptiveOrdering.dense_boundary`](SatBoundary.lean#L1044)
- [`SatBoundary.AdaptiveOrdering.set_pure_literal`](SatBoundary.lean#L1068)
- [`example : ∀ v : Fin 3, ∀ polarity : Bool,`](SatBoundary.lean#L1096)
- [`example : paddedConflict.all (fun c => c.length == 3) = true`](SatBoundary.lean#L1099)
- [`SatBoundary.ImplicationCache.learn_binary_conflict_from_padded`](SatBoundary.lean#L1102)
- [`SatBoundary.ImplicationCache.hiddenChain_unsat`](SatBoundary.lean#L1126)
- [`SatBoundary.ImplicationCache.learned_path_conflict`](SatBoundary.lean#L1159)
- [`SatBoundary.ImplicationCache.matched_feature_scores`](SatBoundary.lean#L1180)
- [`SatBoundary.TaskBound.mem_keys_of_length`](SatBoundary.lean#L1192)
- [`SatBoundary.TaskBound.frontier_length_le`](SatBoundary.lean#L1201)
- [`SatBoundary.TaskBound.children_length`](SatBoundary.lean#L1229)
- [`SatBoundary.TaskBound.sum_le_length_mul`](SatBoundary.lean#L1238)
- [`SatBoundary.TaskBound.fixed_order_task_bound`](SatBoundary.lean#L1251)
- [`SatBoundary.SharedVariableExample.delayed_merge`](SatBoundary.lean#L1283)
- [`SatBoundary.AdaptiveOrdering.equality_block_delays_merge`](SatBoundary.lean#L1297)
- [`SatBoundary.AdaptiveOrdering.equality_block_merges_at_end`](SatBoundary.lean#L1308)
- [`SatBoundary.AdaptiveOrdering.xor_one_choice_stalls`](SatBoundary.lean#L1323)
- [`SatBoundary.AdaptiveOrdering.xor_two_choices_merge`](SatBoundary.lean#L1327)

</details>

### Total-work accounting

[SatNeuralReduction.lean](SatNeuralReduction.lean)

Correctness, polynomial phase count, polynomial phase cost, and complete cost accounting imply a polynomial total-work bound for the modeled run.

<details>
<summary>4 source declarations</summary>

- [`SatNeuralReduction.sum_le_count_mul`](SatNeuralReduction.lean#L28)
- [`SatNeuralReduction.checked_reduction`](SatNeuralReduction.lean#L38)
- [`SatNeuralReduction.probes_from_expanded_misses`](SatNeuralReduction.lean#L65)
- [`SatNeuralReduction.phase_work_model`](SatNeuralReduction.lean#L73)

</details>

### Adaptive splitting and exact caching

[SatNeuralCache.lean](SatNeuralCache.lean)

Checks residual restriction, cache accounting, exponential exact keys for the selector family, and a conditional polynomial bound for bounded-width retained states.

<details>
<summary>23 source declarations</summary>

- [`SatNeuralCache.varIndex_injective`](SatNeuralCache.lean#L27)
- [`SatNeuralCache.residual_is_restriction`](SatNeuralCache.lean#L64)
- [`SatNeuralCache.residual_width`](SatNeuralCache.lean#L76)
- [`SatNeuralCache.root_size`](SatNeuralCache.lean#L91)
- [`SatNeuralCache.residual_unsat`](SatNeuralCache.lean#L107)
- [`SatNeuralCache.markerEq`](SatNeuralCache.lean#L119)
- [`SatNeuralCache.markerMem`](SatNeuralCache.lean#L123)
- [`SatNeuralCache.residual_injective`](SatNeuralCache.lean#L143)
- [`SatNeuralCache.mem_openSlots`](SatNeuralCache.lean#L166)
- [`SatNeuralCache.fewerSlots`](SatNeuralCache.lean#L170)
- [`SatNeuralCache.setAgrees`](SatNeuralCache.lean#L200)
- [`SatNeuralCache.reachesUnderPolicy`](SatNeuralCache.lean#L207)
- [`SatNeuralCache.reachesComplete`](SatNeuralCache.lean#L236)
- [`SatNeuralCache.exponentialKeys`](SatNeuralCache.lean#L242)
- [`SatNeuralCache.sumBound`](SatNeuralCache.lean#L265)
- [`SatNeuralCache.rootInputSize`](SatNeuralCache.lean#L275)
- [`SatNeuralCache.noPolynomialKeyBound`](SatNeuralCache.lean#L294)
- [`SatNeuralCache.CacheRun.accounting`](SatNeuralCache.lean#L330)
- [`SatNeuralCache.CacheRun.totalWork`](SatNeuralCache.lean#L359)
- [`SatNeuralCache.whereEveryProbeCosts`](SatNeuralCache.lean#L367)
- [`SatNeuralCache.exponentialCacheWork`](SatNeuralCache.lean#L376)
- [`SatNeuralCache.codePoolSize`](SatNeuralCache.lean#L394)
- [`SatNeuralCache.boundedWidthCacheWork`](SatNeuralCache.lean#L411)

</details>

### Components and variable renaming

[SatRenamingCache.lean](SatRenamingCache.lean)

Disjoint components and sign-preserving renamings preserve satisfiability. Selector-first search on the anchored connected family still uses exponentially many exact renaming keys.

<details>
<summary>28 source declarations</summary>

- [`SatRenamingCache.actualResidual`](SatRenamingCache.lean#L63)
- [`SatRenamingCache.connected`](SatRenamingCache.lean#L82)
- [`SatRenamingCache.residualWidth`](SatRenamingCache.lean#L121)
- [`SatRenamingCache.unsatisfiable`](SatRenamingCache.lean#L143)
- [`SatRenamingCache.degreeCons`](SatRenamingCache.lean#L159)
- [`SatRenamingCache.degreeAppend`](SatRenamingCache.lean#L162)
- [`SatRenamingCache.degreeFlatMap`](SatRenamingCache.lean#L166)
- [`SatRenamingCache.sumSingle`](SatRenamingCache.lean#L173)
- [`SatRenamingCache.sumZeros`](SatRenamingCache.lean#L185)
- [`SatRenamingCache.tagNegDegree`](SatRenamingCache.lean#L191)
- [`SatRenamingCache.tagAnchorPosDegree`](SatRenamingCache.lean#L213)
- [`SatRenamingCache.blockNegDegree`](SatRenamingCache.lean#L236)
- [`SatRenamingCache.blockAnchorPosDegree`](SatRenamingCache.lean#L257)
- [`SatRenamingCache.tailNegBound`](SatRenamingCache.lean#L271)
- [`SatRenamingCache.anchorNeg`](SatRenamingCache.lean#L275)
- [`SatRenamingCache.anchorPos`](SatRenamingCache.lean#L292)
- [`SatRenamingCache.notAnchorSmall`](SatRenamingCache.lean#L306)
- [`SatRenamingCache.permFlatten`](SatRenamingCache.lean#L356)
- [`SatRenamingCache.innerPermFlatten`](SatRenamingCache.lean#L366)
- [`SatRenamingCache.formulaRenamingPreservesOccurrences`](SatRenamingCache.lean#L372)
- [`SatRenamingCache.componentSatisfiable`](SatRenamingCache.lean#L390)
- [`SatRenamingCache.innerPermSatisfies`](SatRenamingCache.lean#L412)
- [`SatRenamingCache.formulaRenamingSatisfiable`](SatRenamingCache.lean#L435)
- [`SatRenamingCache.mapCount`](SatRenamingCache.lean#L467)
- [`SatRenamingCache.residualsDistinctUnderRenaming`](SatRenamingCache.lean#L484)
- [`SatRenamingCache.connectedResidualsClauseBound`](SatRenamingCache.lean#L531)
- [`SatRenamingCache.exponentialRenamedKeys`](SatRenamingCache.lean#L563)
- [`SatRenamingCache.exponentialRenamedProbes`](SatRenamingCache.lean#L585)

</details>

### Conflict-first and pigeonhole shortcuts

[SatAdaptiveCache.lean](SatAdaptiveCache.lean)

Conflict-first splitting closes the anchored example in both branches. Functional pigeonhole row choices share a smaller renamed grid, with n(n+1)/2 choices in the merged row model.

<details>
<summary>7 source declarations</summary>

- [`SatAdaptiveCache.conflictFirstUnits`](SatAdaptiveCache.lean#L12)
- [`SatAdaptiveCache.restrictGrid`](SatAdaptiveCache.lean#L32)
- [`SatAdaptiveCache.relabelHoles`](SatAdaptiveCache.lean#L83)
- [`SatAdaptiveCache.swapHole_involutive`](SatAdaptiveCache.lean#L104)
- [`SatAdaptiveCache.restrictAnyHole`](SatAdaptiveCache.lean#L119)
- [`SatAdaptiveCache.zeroHoleConflict`](SatAdaptiveCache.lean#L132)
- [`SatAdaptiveCache.mergedRowBranches_exact`](SatAdaptiveCache.lean#L143)

</details>

### Adaptive frontier criterion

[SatCacheFrontier.lean](SatCacheFrontier.lean)

A full depth-d prefix with pairwise non-isomorphic frontier residuals requires at least 2^d keys. The theorem assumes survival and separation.

<details>
<summary>2 source declarations</summary>

- [`SatCacheFrontier.FullPrefix.frontier_length`](SatCacheFrontier.lean#L15)
- [`SatCacheFrontier.frontierCacheLowerBound`](SatCacheFrontier.lean#L26)

</details>

### SAT with a supplied narrow decomposition

[SatLogWidth.lean](SatLogWidth.lean)

Bag-key consistency and table correctness yield a correct SAT decider for valid decompositions and a polynomial work bound under logarithmic width in the stated model.

<details>
<summary>17 source declarations</summary>

- [`SatLogWidth.readback_spec`](SatLogWidth.lean#L17)
- [`SatLogWidth.sum_twos`](SatLogWidth.lean#L26)
- [`SatLogWidth.rows_length`](SatLogWidth.lean#L32)
- [`SatLogWidth.rows_cover`](SatLogWidth.lean#L41)
- [`SatLogWidth.compatible_spec`](SatLogWidth.lean#L89)
- [`SatLogWidth.agrees_of_map_eq`](SatLogWidth.lean#L114)
- [`SatLogWidth.key_sound`](SatLogWidth.lean#L127)
- [`SatLogWidth.formula_covered`](SatLogWidth.lean#L136)
- [`SatLogWidth.holds_transport`](SatLogWidth.lean#L150)
- [`SatLogWidth.table_spec`](SatLogWidth.lean#L156)
- [`SatLogWidth.decideSAT_spec`](SatLogWidth.lean#L211)
- [`SatLogWidth.table_length_le`](SatLogWidth.lean#L228)
- [`SatLogWidth.slots_le`](SatLogWidth.lean#L254)
- [`SatLogWidth.log_width_work`](SatLogWidth.lean#L290)
- [`example (value : Bool) : valid (exampleTree value)`](SatLogWidth.lean#L314)
- [`example : decideSAT (exampleTree true) = true`](SatLogWidth.lean#L317)
- [`example : decideSAT (exampleTree false) = false`](SatLogWidth.lean#L318)

</details>

### Checking decomposition certificates

[SatDecompositionChecker.lean](SatDecompositionChecker.lean)

Executable checks verify coverage, overlap, tree validity, and the width cap. Accepted instances return a correct answer, and overlap keys compare shared assignments.

<details>
<summary>11 source declarations</summary>

- [`SatLogWidth.checkCovered_spec`](SatDecompositionChecker.lean#L11)
- [`SatLogWidth.checkOverlap_spec`](SatDecompositionChecker.lean#L15)
- [`SatLogWidth.checkTree_spec`](SatDecompositionChecker.lean#L35)
- [`SatLogWidth.checkDecomposition_spec`](SatDecompositionChecker.lean#L47)
- [`SatLogWidth.checkedSAT_spec`](SatDecompositionChecker.lean#L55)
- [`SatLogWidth.overlapKey_spec`](SatDecompositionChecker.lean#L71)
- [`example : checkedSAT [[(1, true)], [(1, false)]] (exampleTree false) 1 = some false`](SatDecompositionChecker.lean#L80)
- [`example : checkedSAT [[(1, true)]] (exampleTree false) 1 = none`](SatDecompositionChecker.lean#L81)
- [`example : checkedSAT (formula (exampleTree false)) (exampleTree false) 0 = none`](SatDecompositionChecker.lean#L82)
- [`example : checkTree (.node [] [] (exampleTree true) (exampleTree false)) = false`](SatDecompositionChecker.lean#L83)
- [`example : checkTree (.node [] [[(1, true)]] .empty .empty) = false`](SatDecompositionChecker.lean#L84)

</details>

### Deterministic trie-indexed joins

[SatIndexedJoin.lean](SatIndexedJoin.lean)

Trie lookup and indexed joins agree with the ordinary table semantics. The stated operation-count model stays polynomial at logarithmic width.

<details>
<summary>14 source declarations</summary>

- [`SatLogWidth.BitTrie.contains_insert`](SatIndexedJoin.lean#L31)
- [`SatLogWidth.BitTrie.contains_build`](SatIndexedJoin.lean#L48)
- [`SatLogWidth.indexed_match`](SatIndexedJoin.lean#L71)
- [`SatLogWidth.indexedTable_eq`](SatIndexedJoin.lean#L84)
- [`SatLogWidth.checkedIndexedSAT_eq`](SatIndexedJoin.lean#L97)
- [`SatLogWidth.BitTrie.lookupSteps_le`](SatIndexedJoin.lean#L111)
- [`SatLogWidth.BitTrie.insertSteps_eq`](SatIndexedJoin.lean#L130)
- [`SatLogWidth.overlapKey_length_le`](SatIndexedJoin.lean#L137)
- [`SatLogWidth.bag_le_width`](SatIndexedJoin.lean#L151)
- [`SatLogWidth.indexedSlots_le`](SatIndexedJoin.lean#L156)
- [`SatLogWidth.indexed_log_width_work`](SatIndexedJoin.lean#L184)
- [`example : checkedIndexedSAT (formula (exampleTree true)) (exampleTree true) 1 = some true`](SatIndexedJoin.lean#L202)
- [`example : checkedIndexedSAT (formula (exampleTree false)) (exampleTree false) 1 = some false`](SatIndexedJoin.lean#L203)
- [`example : checkedIndexedSAT [] (exampleTree true) 1 = none`](SatIndexedJoin.lean#L204)

</details>

### Checker bit-cost accounting

[SatCheckerCost.lean](SatCheckerCost.lean)

Bounds support, membership, overlap, and clause-permutation check costs in terms of encoded dimensions under the stated cost model.

<details>
<summary>14 source declarations</summary>

- [`SatLogWidth.clauseCount_le_cells`](SatCheckerCost.lean#L15)
- [`SatLogWidth.literalCount_le_cells`](SatCheckerCost.lean#L20)
- [`SatLogWidth.support_le_cells`](SatCheckerCost.lean#L31)
- [`SatLogWidth.cnfCells_append`](SatCheckerCost.lean#L38)
- [`SatLogWidth.placedCells_le`](SatCheckerCost.lean#L43)
- [`SatLogWidth.memberVisits_le`](SatCheckerCost.lean#L55)
- [`SatLogWidth.overlapSlots_le`](SatCheckerCost.lean#L66)
- [`SatLogWidth.bagCells`](SatCheckerCost.lean#L85)
- [`SatLogWidth.nodeSlots_le`](SatCheckerCost.lean#L90)
- [`SatLogWidth.treeCheckSlots_le`](SatCheckerCost.lean#L113)
- [`SatLogWidth.permutationVisits_le`](SatCheckerCost.lean#L143)
- [`SatLogWidth.permutationCharge_le`](SatCheckerCost.lean#L161)
- [`SatLogWidth.checkerSlots_le`](SatCheckerCost.lean#L175)
- [`SatLogWidth.checker_bit_bound`](SatCheckerCost.lean#L199)

</details>

### Packet decoding and composed costs

[SatEncodedCost.lean](SatEncodedCost.lean)

Checks the packet encoder and decoder, canonical round-trip, sound execution on checked packets, and conditional encoded checker-plus-trie costs.

<details>
<summary>18 source declarations</summary>

- [`SatLogWidth.Encoded.getNat_put`](SatEncodedCost.lean#L23)
- [`SatLogWidth.Encoded.getList_put`](SatEncodedCost.lean#L56)
- [`SatLogWidth.Encoded.getLit_put`](SatEncodedCost.lean#L83)
- [`SatLogWidth.Encoded.getCNF_put`](SatEncodedCost.lean#L92)
- [`SatLogWidth.Encoded.getTree_put`](SatEncodedCost.lean#L115)
- [`SatLogWidth.Encoded.putList_length_ge`](SatEncodedCost.lean#L137)
- [`SatLogWidth.Encoded.putList_count_le`](SatEncodedCost.lean#L147)
- [`SatLogWidth.Encoded.cnfCells_eq`](SatEncodedCost.lean#L153)
- [`SatLogWidth.Encoded.cnfBits_ge`](SatEncodedCost.lean#L159)
- [`SatLogWidth.Encoded.treeBits_ge`](SatEncodedCost.lean#L165)
- [`SatLogWidth.Encoded.nodes_le_cells`](SatEncodedCost.lean#L175)
- [`SatLogWidth.Encoded.decode_encode`](SatEncodedCost.lean#L196)
- [`SatLogWidth.Encoded.decode_canonical`](SatEncodedCost.lean#L218)
- [`SatLogWidth.Encoded.run_encode`](SatEncodedCost.lean#L248)
- [`SatLogWidth.Encoded.run_sound`](SatEncodedCost.lean#L254)
- [`SatLogWidth.Encoded.packet_bit_bound`](SatEncodedCost.lean#L278)
- [`example : (decode [false, false, false, true]).isNone = true`](SatEncodedCost.lean#L324)
- [`example : (decode [true, true]).isNone = true`](SatEncodedCost.lean#L325)

</details>

### Staged bit-machine primitives

[SatBitMachine.lean](SatBitMachine.lean)

Checks simulation of numeral parsing, matching and trie lookup, and equality of the staged input/check/join pipeline with encoded execution. Fuel is bounded under the stated call budgets.

<details>
<summary>20 source declarations</summary>

- [`SatLogWidth.BitMachine.fromRev_append`](SatBitMachine.lean#L52)
- [`SatLogWidth.BitMachine.parseDigits_value`](SatBitMachine.lean#L63)
- [`SatLogWidth.BitMachine.numeral_tape_sim`](SatBitMachine.lean#L86)
- [`SatLogWidth.BitMachine.numeral_sim`](SatBitMachine.lean#L110)
- [`SatLogWidth.BitMachine.match_sim`](SatBitMachine.lean#L134)
- [`SatLogWidth.BitMachine.trie_lookup_sim`](SatBitMachine.lean#L167)
- [`SatLogWidth.BitMachine.machineNat_eq`](SatBitMachine.lean#L193)
- [`SatLogWidth.BitMachine.readTree_eq`](SatBitMachine.lean#L216)
- [`SatLogWidth.BitMachine.eqBits_eq`](SatBitMachine.lean#L234)
- [`SatLogWidth.BitMachine.machineDecode_eq`](SatBitMachine.lean#L246)
- [`SatLogWidth.BitMachine.putNat_injective`](SatBitMachine.lean#L250)
- [`SatLogWidth.BitMachine.member_eq`](SatBitMachine.lean#L259)
- [`SatLogWidth.BitMachine.checkTreeUsing_eq`](SatBitMachine.lean#L283)
- [`SatLogWidth.BitMachine.clauseBits_injective`](SatBitMachine.lean#L289)
- [`SatLogWidth.BitMachine.clauseBEq_eq`](SatBitMachine.lean#L302)
- [`SatLogWidth.BitMachine.machineCheck_eq`](SatBitMachine.lean#L315)
- [`SatLogWidth.BitMachine.machineLookup_eq`](SatBitMachine.lean#L323)
- [`SatLogWidth.BitMachine.machineTable_eq`](SatBitMachine.lean#L339)
- [`SatLogWidth.BitMachine.stagedRun_eq`](SatBitMachine.lean#L350)
- [`SatLogWidth.BitMachine.dispatchFuel_le`](SatBitMachine.lean#L374)

</details>

## Resolution, RUP, and DRAT

### Transporting cached resolution proofs

[SatResolutionCache.lean](SatResolutionCache.lean)

Renaming, lifting, split refutations, and guarded cache expansion produce valid resolution derivations under the model’s compatibility assumptions.

<details>
<summary>11 source declarations</summary>

- [`SatResolutionCache.rename_subset`](SatResolutionCache.lean#L24)
- [`SatResolutionCache.transport`](SatResolutionCache.lean#L32)
- [`SatResolutionCache.transport_refutation`](SatResolutionCache.lean#L45)
- [`SatResolutionCache.liftGuard`](SatResolutionCache.lean#L54)
- [`SatResolutionCache.liftRefutation`](SatResolutionCache.lean#L87)
- [`SatResolutionCache.restrict_covered`](SatResolutionCache.lean#L97)
- [`SatResolutionCache.liftRestrictedRefutation`](SatResolutionCache.lean#L118)
- [`SatResolutionCache.learnFromCache`](SatResolutionCache.lean#L127)
- [`SatResolutionCache.splitRefutation`](SatResolutionCache.lean#L139)
- [`SatResolutionCache.expandInputs`](SatResolutionCache.lean#L157)
- [`SatResolutionCache.expandCache`](SatResolutionCache.lean#L179)

</details>

### Resolution DAG compilation

[SatResolutionDag.lean](SatResolutionDag.lean)

Checks guarded proof sharing, exponential guard families, support accounting, subsumption, and compilation to resolution.

<details>
<summary>24 source declarations</summary>

- [`SatResolutionDag.Step.mono`](SatResolutionDag.lean#L22)
- [`SatResolutionDag.Trace.append`](SatResolutionDag.lean#L28)
- [`SatResolutionDag.translated_subset`](SatResolutionDag.lean#L38)
- [`SatResolutionDag.resolve_subset`](SatResolutionDag.lean#L46)
- [`SatResolutionDag.translateStep`](SatResolutionDag.lean#L56)
- [`SatResolutionDag.translateTrace`](SatResolutionDag.lean#L72)
- [`SatResolutionDag.cacheBlock`](SatResolutionDag.lean#L90)
- [`SatResolutionDag.restrictionCovers`](SatResolutionDag.lean#L102)
- [`SatResolutionDag.compile`](SatResolutionDag.lean#L138)
- [`SatResolutionDag.compileRefutation`](SatResolutionDag.lean#L165)
- [`SatResolutionDag.Trace.removeDuplicates`](SatResolutionDag.lean#L173)
- [`SatResolutionDag.Trace.boundBySupport`](SatResolutionDag.lean#L202)
- [`SatResolutionDag.Trace.removeSubsumed`](SatResolutionDag.lean#L211)
- [`SatResolutionDag.Trace.removeSubsumedRefutation`](SatResolutionDag.lean#L241)
- [`SatResolutionDag.Trace.toPlain`](SatResolutionDag.lean#L263)
- [`SatResolutionDag.compilePlainRefutation`](SatResolutionDag.lean#L298)
- [`SatResolutionDag.GuardFamily.subset_iff`](SatResolutionDag.lean#L310)
- [`SatResolutionDag.GuardFamily.assignments_length`](SatResolutionDag.lean#L330)
- [`SatResolutionDag.GuardFamily.assignments_nodup`](SatResolutionDag.lean#L335)
- [`SatResolutionDag.GuardFamily.oneLine`](SatResolutionDag.lean#L357)
- [`SatResolutionDag.GuardFamily.containsFalse`](SatResolutionDag.lean#L367)
- [`SatResolutionDag.GuardFamily.coversConflict`](SatResolutionDag.lean#L376)
- [`SatResolutionDag.GuardFamily.replay`](SatResolutionDag.lean#L391)
- [`SatResolutionDag.GuardFamily.exponentialGuards`](SatResolutionDag.lean#L403)

</details>

### Trimming replay guards

[SatResolutionSlice.lean](SatResolutionSlice.lean)

Slices the replay using guard witnesses, removes weakening from refutations, and transfers resolution lower bounds through the replay budget.

<details>
<summary>21 source declarations</summary>

- [`SatResolutionSlice.Step.dependencies`](SatResolutionSlice.lean#L8)
- [`SatResolutionSlice.slice`](SatResolutionSlice.lean#L28)
- [`SatResolutionSlice.sliceRefutation`](SatResolutionSlice.lean#L60)
- [`SatResolutionSlice.filterCover`](SatResolutionSlice.lean#L76)
- [`SatResolutionSlice.relevantGuard_false`](SatResolutionSlice.lean#L86)
- [`SatResolutionSlice.replayRelevant`](SatResolutionSlice.lean#L104)
- [`SatResolutionSlice.replaySliced`](SatResolutionSlice.lean#L120)
- [`SatResolutionSlice.unassignedWitnesses`](SatResolutionSlice.lean#L140)
- [`SatResolutionSlice.sublists_length`](SatResolutionSlice.lean#L160)
- [`SatResolutionSlice.sublist_mem`](SatResolutionSlice.lean#L166)
- [`SatResolutionSlice.linePool_length`](SatResolutionSlice.lean#L178)
- [`SatResolutionSlice.linePool_mem`](SatResolutionSlice.lean#L187)
- [`SatResolutionSlice.BoundedReplay.traceAndSupport`](SatResolutionSlice.lean#L212)
- [`SatResolutionSlice.boundedReplay_refutation`](SatResolutionSlice.lean#L237)
- [`SatResolutionSlice.pivotAbsent`](SatResolutionSlice.lean#L257)
- [`SatResolutionSlice.stripPivot`](SatResolutionSlice.lean#L264)
- [`SatResolutionSlice.removeWeakening`](SatResolutionSlice.lean#L274)
- [`SatResolutionSlice.removeWeakeningRefutation`](SatResolutionSlice.lean#L314)
- [`SatResolutionSlice.boundedReplayPure`](SatResolutionSlice.lean#L322)
- [`SatResolutionSlice.lowerBoundTransfers`](SatResolutionSlice.lean#L332)
- [`SatResolutionSlice.paddedHitsCollapse`](SatResolutionSlice.lean#L342)

</details>

### Replay trade-offs

[SatResolutionParameters.lean](SatResolutionParameters.lean)

Checks exact constrained-cache counts and how ordinary clauses, renamed bodies, and guard footprint enter the A + (M+1)·2^s budget.

<details>
<summary>23 source declarations</summary>

- [`SatResolutionParameters.negative_nodup`](SatResolutionParameters.lean#L14)
- [`SatResolutionParameters.negative_only`](SatResolutionParameters.lean#L20)
- [`SatResolutionParameters.filter_ne_length`](SatResolutionParameters.lean#L27)
- [`SatResolutionParameters.Shape.next`](SatResolutionParameters.lean#L42)
- [`SatResolutionParameters.baseShape`](SatResolutionParameters.lean#L48)
- [`SatResolutionParameters.resolventShape`](SatResolutionParameters.lean#L54)
- [`SatResolutionParameters.traceShape`](SatResolutionParameters.lean#L77)
- [`SatResolutionParameters.pureLowerBound`](SatResolutionParameters.lean#L88)
- [`SatResolutionParameters.replayTradeoff`](SatResolutionParameters.lean#L94)
- [`SatResolutionParameters.excludesFixedBudgets`](SatResolutionParameters.lean#L102)
- [`SatResolutionParameters.allTrueResidual`](SatResolutionParameters.lean#L116)
- [`SatResolutionParameters.fixedHitFootprint`](SatResolutionParameters.lean#L133)
- [`SatResolutionParameters.negative_succ`](SatResolutionParameters.lean#L150)
- [`SatResolutionParameters.ordinaryPrefix`](SatResolutionParameters.lean#L156)
- [`SatResolutionParameters.ordinaryRefutation`](SatResolutionParameters.lean#L186)
- [`SatResolutionParameters.pureExact`](SatResolutionParameters.lean#L192)
- [`SatResolutionParameters.prefixAssigned`](SatResolutionParameters.lean#L203)
- [`SatResolutionParameters.trimmedStepGuard`](SatResolutionParameters.lean#L208)
- [`SatResolutionParameters.keepNextNegative`](SatResolutionParameters.lean#L218)
- [`SatResolutionParameters.cachePrefix`](SatResolutionParameters.lean#L229)
- [`SatResolutionParameters.cacheRefutation`](SatResolutionParameters.lean#L271)
- [`SatResolutionParameters.rename_id`](SatResolutionParameters.lean#L277)
- [`SatResolutionParameters.singleHitRefutation`](SatResolutionParameters.lean#L286)

</details>

### Unary pigeonhole encoding and transfer

[SatResolutionPigeonhole.lean](SatResolutionPigeonhole.lean)

Checks input size and unsatisfiability, and transfers all-line resolution lower bounds to replay budgets after accounting for input clauses.

<details>
<summary>8 source declarations</summary>

- [`SatResolutionPigeonhole.flatMap_length`](SatResolutionPigeonhole.lean#L30)
- [`SatResolutionPigeonhole.flattened_length`](SatResolutionPigeonhole.lean#L40)
- [`SatResolutionPigeonhole.inputSize`](SatResolutionPigeonhole.lean#L49)
- [`SatResolutionPigeonhole.var_injective_on_holes`](SatResolutionPigeonhole.lean#L71)
- [`SatResolutionPigeonhole.pair_mem`](SatResolutionPigeonhole.lean#L82)
- [`SatResolutionPigeonhole.unsatisfiable`](SatResolutionPigeonhole.lean#L102)
- [`SatResolutionPigeonhole.transfer`](SatResolutionPigeonhole.lean#L156)
- [`SatResolutionPigeonhole.superpolynomialReplay`](SatResolutionPigeonhole.lean#L175)

</details>

### Critical assignments and greedy restrictions

[SatResolutionCritical.lean](SatResolutionCritical.lean)

Checks the pigeonhole width bottleneck, preservation under restrictions, and decay of tracked wide lines.

<details>
<summary>29 source declarations</summary>

- [`SatResolutionCritical.criticalExists`](SatResolutionCritical.lean#L27)
- [`SatResolutionCritical.Critical.swapOmitted`](SatResolutionCritical.lean#L45)
- [`SatResolutionCritical.emptyBad`](SatResolutionCritical.lean#L75)
- [`SatResolutionCritical.edgeOfSwap`](SatResolutionCritical.lean#L81)
- [`SatResolutionCritical.mem_badRows`](SatResolutionCritical.lean#L111)
- [`SatResolutionCritical.mem_goodRows`](SatResolutionCritical.lean#L116)
- [`SatResolutionCritical.rows_partition`](SatResolutionCritical.lean#L121)
- [`SatResolutionCritical.picked_spec`](SatResolutionCritical.lean#L138)
- [`SatResolutionCritical.allEdges`](SatResolutionCritical.lean#L143)
- [`SatResolutionCritical.widthFromBadRows`](SatResolutionCritical.lean#L189)
- [`SatResolutionCritical.expandLiteral_correct`](SatResolutionCritical.lean#L214)
- [`SatResolutionCritical.expand_correct`](SatResolutionCritical.lean#L253)
- [`SatResolutionCritical.resolutionSound`](SatResolutionCritical.lean#L264)
- [`SatResolutionCritical.badResolution`](SatResolutionCritical.lean#L278)
- [`SatResolutionCritical.divModVar`](SatResolutionCritical.lean#L293)
- [`SatResolutionCritical.initialBad`](SatResolutionCritical.lean#L301)
- [`SatResolutionCritical.initialBadCount`](SatResolutionCritical.lean#L348)
- [`SatResolutionCritical.badCountResolution`](SatResolutionCritical.lean#L374)
- [`SatResolutionCritical.emptyBadCount`](SatResolutionCritical.lean#L387)
- [`SatResolutionCritical.bottleneck`](SatResolutionCritical.lean#L398)
- [`SatResolutionCritical.pigeonholeWideLine`](SatResolutionCritical.lean#L427)
- [`SatResolutionCritical.sumMapAdd`](SatResolutionCritical.lean#L445)
- [`SatResolutionCritical.sumIndicators`](SatResolutionCritical.lean#L451)
- [`SatResolutionCritical.doubleCount`](SatResolutionCritical.lean#L458)
- [`SatResolutionCritical.sumLower`](SatResolutionCritical.lean#L473)
- [`SatResolutionCritical.sumUpper`](SatResolutionCritical.lean#L483)
- [`SatResolutionCritical.greedyEdge`](SatResolutionCritical.lean#L496)
- [`SatResolutionCritical.restrictEdges_correct`](SatResolutionCritical.lean#L546)
- [`SatResolutionCritical.greedyRestriction`](SatResolutionCritical.lean#L583)

</details>

### Exponential pigeonhole resolution bound

[SatResolutionRestriction.lean](SatResolutionRestriction.lean)

Checks full-DAG restrictions and derives exponential and superpolynomial pure-resolution and corresponding replay bounds on unary pigeonhole formulas.

<details>
<summary>53 source declarations</summary>

- [`SatResolutionRestriction.insert_ne`](SatResolutionRestriction.lean#L10)
- [`SatResolutionRestriction.delete_insert`](SatResolutionRestriction.lean#L14)
- [`SatResolutionRestriction.insert_delete`](SatResolutionRestriction.lean#L19)
- [`SatResolutionRestriction.insert_lt`](SatResolutionRestriction.lean#L24)
- [`SatResolutionRestriction.delete_lt`](SatResolutionRestriction.lean#L29)
- [`SatResolutionRestriction.liftCritical`](SatResolutionRestriction.lean#L41)
- [`SatResolutionRestriction.reduceWellFormed`](SatResolutionRestriction.lean#L108)
- [`SatResolutionRestriction.reduceTruth`](SatResolutionRestriction.lean#L126)
- [`SatResolutionRestriction.Dag.add`](SatResolutionRestriction.lean#L182)
- [`SatResolutionRestriction.restrictDag`](SatResolutionRestriction.lean#L195)
- [`SatResolutionRestriction.restrictRepeated`](SatResolutionRestriction.lean#L234)
- [`SatResolutionRestriction.Plan.empty`](SatResolutionRestriction.lean#L244)
- [`SatResolutionRestriction.restrictRefutation`](SatResolutionRestriction.lean#L250)
- [`SatResolutionRestriction.expandWellFormed`](SatResolutionRestriction.lean#L263)
- [`SatResolutionRestriction.fromPure`](SatResolutionRestriction.lean#L283)
- [`SatResolutionRestriction.pureRefutationRestricts`](SatResolutionRestriction.lean#L300)
- [`SatResolutionRestriction.reject_some`](SatResolutionRestriction.lean#L327)
- [`SatResolutionRestriction.restrictBase`](SatResolutionRestriction.lean#L330)
- [`SatResolutionRestriction.mem_badList`](SatResolutionRestriction.lean#L349)
- [`SatResolutionRestriction.badListNodup`](SatResolutionRestriction.lean#L361)
- [`SatResolutionRestriction.badListInference`](SatResolutionRestriction.lean#L366)
- [`SatResolutionRestriction.parentCount`](SatResolutionRestriction.lean#L380)
- [`SatResolutionRestriction.baseSmall`](SatResolutionRestriction.lean#L391)
- [`SatResolutionRestriction.dagBottleneck`](SatResolutionRestriction.lean#L409)
- [`SatResolutionRestriction.dagWideLine`](SatResolutionRestriction.lean#L433)
- [`SatResolutionRestriction.initialBaseGood`](SatResolutionRestriction.lean#L458)
- [`SatResolutionRestriction.mem_grid`](SatResolutionRestriction.lean#L481)
- [`SatResolutionRestriction.gridLength`](SatResolutionRestriction.lean#L493)
- [`SatResolutionRestriction.nodupMap`](SatResolutionRestriction.lean#L501)
- [`SatResolutionRestriction.gridNodup`](SatResolutionRestriction.lean#L507)
- [`SatResolutionRestriction.dagGridWideLine`](SatResolutionRestriction.lean#L525)
- [`SatResolutionRestriction.reduceWidth`](SatResolutionRestriction.lean#L558)
- [`SatResolutionRestriction.wideLines_length`](SatResolutionRestriction.lean#L594)
- [`SatResolutionRestriction.wideMem`](SatResolutionRestriction.lean#L598)
- [`SatResolutionRestriction.countAfterRestriction`](SatResolutionRestriction.lean#L609)
- [`SatResolutionRestriction.discardBlockPositive`](SatResolutionRestriction.lean#L662)
- [`SatResolutionRestriction.countPositive`](SatResolutionRestriction.lean#L665)
- [`SatResolutionRestriction.greedyStep`](SatResolutionRestriction.lean#L679)
- [`SatResolutionRestriction.runGreedy`](SatResolutionRestriction.lean#L725)
- [`SatResolutionRestriction.exponentialCount`](SatResolutionRestriction.lean#L741)
- [`SatResolutionRestriction.reduceTo`](SatResolutionRestriction.lean#L779)
- [`SatResolutionRestriction.refutationExponentialWith`](SatResolutionRestriction.lean#L790)
- [`SatResolutionRestriction.refutationExponential`](SatResolutionRestriction.lean#L823)
- [`SatResolutionRestriction.pigeonholeExponentialOfLe`](SatResolutionRestriction.lean#L828)
- [`SatResolutionRestriction.pigeonholeExponential`](SatResolutionRestriction.lean#L835)
- [`SatResolutionRestriction.pigeonholeReplayExponential`](SatResolutionRestriction.lean#L841)
- [`SatResolutionRestriction.pairsQuadratic`](SatResolutionRestriction.lean#L849)
- [`SatResolutionRestriction.sizeCubic`](SatResolutionRestriction.lean#L858)
- [`SatResolutionRestriction.lePowerTwo`](SatResolutionRestriction.lean#L876)
- [`SatResolutionRestriction.squareLePowerTwo`](SatResolutionRestriction.lean#L884)
- [`SatResolutionRestriction.polynomialVsExponential`](SatResolutionRestriction.lean#L898)
- [`SatResolutionRestriction.pigeonholeSuperpolynomialResolution`](SatResolutionRestriction.lean#L942)
- [`SatResolutionRestriction.pigeonholeSuperpolynomialReplay`](SatResolutionRestriction.lean#L950)

</details>

### Bounded-fan-in semantic proofs

[SatResolutionStrong.lean](SatResolutionStrong.lean)

Extends the pigeonhole bound to the stated semantic inference rules, functionality and onto axioms, and selected growing fan-in. Unbounded fan-in permits a one-line semantic refutation.

<details>
<summary>14 source declarations</summary>

- [`SatResolutionStrong.criticalOfBoolean`](SatResolutionStrong.lean#L35)
- [`SatResolutionStrong.ClauseDagWith.addBoolean`](SatResolutionStrong.lean#L50)
- [`SatResolutionStrong.expandDag`](SatResolutionStrong.lean#L56)
- [`SatResolutionStrong.baseWithExtras`](SatResolutionStrong.lean#L79)
- [`SatResolutionStrong.strongerExponentialWith`](SatResolutionStrong.lean#L92)
- [`SatResolutionStrong.strongerExponential`](SatResolutionStrong.lean#L115)
- [`SatResolutionStrong.distinctPair`](SatResolutionStrong.lean#L130)
- [`SatResolutionStrong.functionalityValid`](SatResolutionStrong.lean#L143)
- [`SatResolutionStrong.ontoValid`](SatResolutionStrong.lean#L156)
- [`SatResolutionStrong.functionalOntoExponentialWith`](SatResolutionStrong.lean#L166)
- [`SatResolutionStrong.functionalOntoExponential`](SatResolutionStrong.lean#L175)
- [`SatResolutionStrong.holesForFanIn_cubic`](SatResolutionStrong.lean#L187)
- [`SatResolutionStrong.growingFanInExponential`](SatResolutionStrong.lean#L196)
- [`SatResolutionStrong.unboundedFanInOneLine`](SatResolutionStrong.lean#L206)

</details>

### RUP propagation budget

[SatResolutionRup.lean](SatResolutionRup.lean)

Compiles RUP to pure resolution and back with matching budgets when propagation steps are counted as specified. The pigeonhole propagation lower bound follows.

<details>
<summary>15 source declarations</summary>

- [`SatResolutionRup.flip_flip`](SatResolutionRup.lean#L15)
- [`SatResolutionRup.consistentCons`](SatResolutionRup.lean#L38)
- [`SatResolutionRup.Propagates.consistent`](SatResolutionRup.lean#L53)
- [`SatResolutionRup.notTautOfSubset`](SatResolutionRup.lean#L62)
- [`SatResolutionRup.represented`](SatResolutionRup.lean#L71)
- [`SatResolutionRup.resolveRejected`](SatResolutionRup.lean#L76)
- [`SatResolutionRup.unwind`](SatResolutionRup.lean#L89)
- [`SatResolutionRup.compile`](SatResolutionRup.lean#L130)
- [`SatResolutionRup.compileRefutation`](SatResolutionRup.lean#L161)
- [`SatResolutionRup.coveredByPivot`](SatResolutionRup.lean#L171)
- [`SatResolutionRup.learnResolvent`](SatResolutionRup.lean#L180)
- [`SatResolutionRup.fromPure`](SatResolutionRup.lean#L212)
- [`SatResolutionRup.equalBudget`](SatResolutionRup.lean#L223)
- [`SatResolutionRup.pigeonholeRupExponential`](SatResolutionRup.lean#L235)
- [`SatResolutionRup.pigeonholeRupSuperpolynomial`](SatResolutionRup.lean#L243)

</details>

### RUP additions with fresh variables

[SatResolutionRupAdditions.lean](SatResolutionRupAdditions.lean)

Projects out fresh variables and proves an exponential pigeonhole clause-addition lower bound for RUP.

<details>
<summary>25 source declarations</summary>

- [`SatResolutionRupAdditions.mem_keep`](SatResolutionRupAdditions.lean#L24)
- [`SatResolutionRupAdditions.keepSubset`](SatResolutionRupAdditions.lean#L28)
- [`SatResolutionRupAdditions.survivalSubset`](SatResolutionRupAdditions.lean#L34)
- [`SatResolutionRupAdditions.survivesCons`](SatResolutionRupAdditions.lean#L38)
- [`SatResolutionRupAdditions.keepCons`](SatResolutionRupAdditions.lean#L46)
- [`SatResolutionRupAdditions.dropCons`](SatResolutionRupAdditions.lean#L50)
- [`SatResolutionRupAdditions.rejectProjection`](SatResolutionRupAdditions.lean#L54)
- [`SatResolutionRupAdditions.projectedMem`](SatResolutionRupAdditions.lean#L68)
- [`SatResolutionRupAdditions.projectWitness`](SatResolutionRupAdditions.lean#L74)
- [`SatResolutionRupAdditions.projectPropagation`](SatResolutionRupAdditions.lean#L89)
- [`SatResolutionRupAdditions.projectConflict`](SatResolutionRupAdditions.lean#L133)
- [`SatResolutionRupAdditions.propagatedVariablesNodup`](SatResolutionRupAdditions.lean#L144)
- [`SatResolutionRupAdditions.propagatedInRange`](SatResolutionRupAdditions.lean#L164)
- [`SatResolutionRupAdditions.projectedPropagationBudget`](SatResolutionRupAdditions.lean#L176)
- [`SatResolutionRupAdditions.keepTautological`](SatResolutionRupAdditions.lean#L185)
- [`SatResolutionRupAdditions.keepNonTautological`](SatResolutionRupAdditions.lean#L197)
- [`SatResolutionRupAdditions.projectTrace`](SatResolutionRupAdditions.lean#L215)
- [`SatResolutionRupAdditions.pairEndpoints`](SatResolutionRupAdditions.lean#L255)
- [`SatResolutionRupAdditions.varInRange`](SatResolutionRupAdditions.lean#L266)
- [`SatResolutionRupAdditions.pigeonholeLiteralBound`](SatResolutionRupAdditions.lean#L273)
- [`SatResolutionRupAdditions.projectPigeonhole`](SatResolutionRupAdditions.lean#L287)
- [`SatResolutionRupAdditions.pigeonholeAdditionProduct`](SatResolutionRupAdditions.lean#L309)
- [`SatResolutionRupAdditions.squareStep`](SatResolutionRupAdditions.lean#L319)
- [`SatResolutionRupAdditions.vocabularyGrowth`](SatResolutionRupAdditions.lean#L325)
- [`SatResolutionRupAdditions.pigeonholeAdditionExponential`](SatResolutionRupAdditions.lean#L344)

</details>

### RAT soundness and projection limit

[SatResolutionDrat.lean](SatResolutionDrat.lean)

Checks satisfiability preservation and projection for retained pivots. A checked fresh-pivot example breaks unrestricted projection.

<details>
<summary>21 source declarations</summary>

- [`SatResolutionDrat.falsifiesCons`](SatResolutionDrat.lean#L36)
- [`SatResolutionDrat.flipFalse`](SatResolutionDrat.lean#L44)
- [`SatResolutionDrat.propagationSound`](SatResolutionDrat.lean#L49)
- [`SatResolutionDrat.rupSound`](SatResolutionDrat.lean#L62)
- [`SatResolutionDrat.repairOnlyLosesComplement`](SatResolutionDrat.lean#L81)
- [`SatResolutionDrat.ratPreservesSatisfiability`](SatResolutionDrat.lean#L95)
- [`SatResolutionDrat.dratPreservesSatisfiability`](SatResolutionDrat.lean#L121)
- [`SatResolutionDrat.projectRup`](SatResolutionDrat.lean#L140)
- [`SatResolutionDrat.asymmetricSurvives`](SatResolutionDrat.lean#L146)
- [`SatResolutionDrat.keepAsymmetric`](SatResolutionDrat.lean#L154)
- [`SatResolutionDrat.projectRatOn`](SatResolutionDrat.lean#L165)
- [`SatResolutionDrat.vacuousRat`](SatResolutionDrat.lean#L177)
- [`SatResolutionDrat.pivotAbsent`](SatResolutionDrat.lean#L184)
- [`SatResolutionDrat.extensionRat`](SatResolutionDrat.lean#L192)
- [`SatResolutionDrat.asymmetricBlocked`](SatResolutionDrat.lean#L202)
- [`SatResolutionDrat.introduceAnd`](SatResolutionDrat.lean#L217)
- [`SatResolutionDrat.introduceCookGate`](SatResolutionDrat.lean#L253)
- [`SatResolutionDrat.resolventRup`](SatResolutionDrat.lean#L294)
- [`SatResolutionDrat.extendedResolutionToDrat`](SatResolutionDrat.lean#L325)
- [`SatResolutionDrat.pigeonholeDratUpperOfExtended`](SatResolutionDrat.lean#L334)
- [`SatResolutionDrat.freshPivotBreaksProjection`](SatResolutionDrat.lean#L349)

</details>

### Polynomial pigeonhole DRAT refutations

[SatResolutionCook.lean](SatResolutionCook.lean)

Formalizes Cook-style extensions, proves the full unary pigeonhole DRAT construction, and checks exact and quartic addition counts.

<details>
<summary>37 source declarations</summary>

- [`SatResolutionCook.flip_pos`](SatResolutionCook.lean#L20)
- [`SatResolutionCook.flip_neg`](SatResolutionCook.lean#L21)
- [`SatResolutionCook.Has.ofMem`](SatResolutionCook.lean#L27)
- [`SatResolutionCook.Has.mono`](SatResolutionCook.lean#L30)
- [`SatResolutionCook.rejectsGuard`](SatResolutionCook.lean#L42)
- [`SatResolutionCook.rejectsUnit`](SatResolutionCook.lean#L45)
- [`SatResolutionCook.addRejected`](SatResolutionCook.lean#L49)
- [`SatResolutionCook.rejectedAppend`](SatResolutionCook.lean#L53)
- [`SatResolutionCook.UnitPlan.normalize`](SatResolutionCook.lean#L63)
- [`SatResolutionCook.UnitPlan.finish`](SatResolutionCook.lean#L95)
- [`SatResolutionCook.UnitPlan.addReason`](SatResolutionCook.lean#L103)
- [`SatResolutionCook.UnitPlan.addList`](SatResolutionCook.lean#L113)
- [`SatResolutionCook.rowMember`](SatResolutionCook.lean#L136)
- [`SatResolutionCook.rowStep`](SatResolutionCook.lean#L140)
- [`SatResolutionCook.Inputs.mono`](SatResolutionCook.lean#L203)
- [`SatResolutionCook.collisionAidRup`](SatResolutionCook.lean#L212)
- [`SatResolutionCook.collisionRup`](SatResolutionCook.lean#L232)
- [`SatResolutionCook.nativeFormula`](SatResolutionCook.lean#L286)
- [`SatResolutionCook.oldRows`](SatResolutionCook.lean#L291)
- [`SatResolutionCook.collisionJobMem`](SatResolutionCook.lean#L296)
- [`SatResolutionCook.oldCollisions`](SatResolutionCook.lean#L301)
- [`SatResolutionCook.pairBounds`](SatResolutionCook.lean#L314)
- [`SatResolutionCook.collisionJobsValid`](SatResolutionCook.lean#L330)
- [`SatResolutionCook.gateMember`](SatResolutionCook.lean#L344)
- [`SatResolutionCook.gateFresh`](SatResolutionCook.lean#L348)
- [`SatResolutionCook.addGates`](SatResolutionCook.lean#L360)
- [`SatResolutionCook.addCollisions`](SatResolutionCook.lean#L397)
- [`SatResolutionCook.addRows`](SatResolutionCook.lean#L418)
- [`SatResolutionCook.oldVarBound`](SatResolutionCook.lean#L435)
- [`SatResolutionCook.gridFresh`](SatResolutionCook.lean#L441)
- [`SatResolutionCook.reduceGrid`](SatResolutionCook.lean#L462)
- [`SatResolutionCook.twicePairs`](SatResolutionCook.lean#L518)
- [`SatResolutionCook.roundCostExact`](SatResolutionCook.lean#L534)
- [`SatResolutionCook.refuteGrid`](SatResolutionCook.lean#L550)
- [`SatResolutionCook.pigeonholeDrat`](SatResolutionCook.lean#L564)
- [`SatResolutionCook.additionCountClosed`](SatResolutionCook.lean#L574)
- [`SatResolutionCook.additionCountQuartic`](SatResolutionCook.lean#L585)

</details>

## Tseitin search and canonical keys

### Cycle collisions on a rigid graph

[SatTseitinCache.lean](SatTseitinCache.lean)

Checks parity restriction, independent forest charges, Frucht graph rigidity, and a same-label CNF collision after unit propagation.

<details>
<summary>18 source declarations</summary>

- [`SatTseitinCache.parity_append`](SatTseitinCache.lean#L18)
- [`SatTseitinCache.restrictParity`](SatTseitinCache.lean#L29)
- [`SatTseitinCache.leafPropagates`](SatTseitinCache.lean#L40)
- [`SatTseitinCache.parity_zero`](SatTseitinCache.lean#L48)
- [`SatTseitinCache.triangle_zero`](SatTseitinCache.lean#L55)
- [`SatTseitinCache.triangle_cache_collision`](SatTseitinCache.lean#L62)
- [`SatTseitinCache.foldAbsent`](SatTseitinCache.lean#L77)
- [`SatTseitinCache.pivotOrder_injective`](SatTseitinCache.lean#L93)
- [`SatTseitinCache.labelledCharges_count`](SatTseitinCache.lean#L125)
- [`SatTseitinCache.baseColors`](SatTseitinCache.lean#L174)
- [`SatTseitinCache.refinementCertificate`](SatTseitinCache.lean#L177)
- [`SatTseitinCache.distinctFinalColors`](SatTseitinCache.lean#L185)
- [`SatTseitinCache.fruchtRigid`](SatTseitinCache.lean#L191)
- [`SatTseitinCache.explored_sound`](SatTseitinCache.lean#L240)
- [`SatTseitinCache.connectedCertificate`](SatTseitinCache.lean#L254)
- [`SatTseitinCache.fruchtRemainingConnected`](SatTseitinCache.lean#L259)
- [`SatTseitinCache.fruchtCNFCollision`](SatTseitinCache.lean#L295)
- [`SatTseitinCache.noResidualUnitsOrConflict`](SatTseitinCache.lean#L304)

</details>

### Girth and labelled charge equality

[SatTseitinGirth.lean](SatTseitinGirth.lean)

Two assignments on a fixed edge set collide in labelled charges exactly when their disagreement has even degree everywhere. Checks the below-distance count and a six-cycle CNF collision.

<details>
<summary>11 source declarations</summary>

- [`SatTseitinGirth.disagreement_sublist`](SatTseitinGirth.lean#L13)
- [`SatTseitinGirth.disagreement_empty`](SatTseitinGirth.lean#L28)
- [`SatTseitinGirth.disagreement_parity`](SatTseitinGirth.lean#L47)
- [`SatTseitinGirth.charge_collision_iff`](SatTseitinGirth.lean#L83)
- [`SatTseitinGirth.collision_requires_distance`](SatTseitinGirth.lean#L102)
- [`SatTseitinGirth.below_distance_injective`](SatTseitinGirth.lean#L113)
- [`SatTseitinGirth.below_distance_count`](SatTseitinGirth.lean#L125)
- [`SatTseitinGirth.walk_boundary`](SatTseitinGirth.lean#L151)
- [`SatTseitinGirth.closed_walk_even`](SatTseitinGirth.lean#L165)
- [`SatTseitinGirth.fixtureCNFCollision`](SatTseitinGirth.lean#L201)
- [`SatTseitinGirth.fixtureResidualStable`](SatTseitinGirth.lean#L205)

</details>

### Surviving odd components

[SatTseitinExpansion.lean](SatTseitinExpansion.lean)

Checks the expansion-based majority component, odd-preserving bridge choices, an exponential history count with partition accounting, and its loss under grouping.

<details>
<summary>14 source declarations</summary>

- [`SatTseitinExpansion.expansionSum`](SatTseitinExpansion.lean#L12)
- [`SatTseitinExpansion.giantExists`](SatTseitinExpansion.lean#L26)
- [`SatTseitinExpansion.outsideBudget`](SatTseitinExpansion.lean#L40)
- [`SatTseitinExpansion.keepOddAcrossBridge`](SatTseitinExpansion.lean#L49)
- [`SatTseitinExpansion.keepOddAcrossNonbridge`](SatTseitinExpansion.lean#L56)
- [`SatTseitinExpansion.cutSum`](SatTseitinExpansion.lean#L60)
- [`SatTseitinExpansion.nonbridgeDeletionBudget`](SatTseitinExpansion.lean#L74)
- [`SatTseitinExpansion.HistoryPrefix.leavesLower`](SatTseitinExpansion.lean#L101)
- [`SatTseitinExpansion.historiesBeforeCaching`](SatTseitinExpansion.lean#L115)
- [`SatTseitinExpansion.HistoryPrefix.minForks_mem`](SatTseitinExpansion.lean#L127)
- [`SatTseitinExpansion.exponentialHistoriesFromPartitions`](SatTseitinExpansion.lean#L145)
- [`SatTseitinExpansion.sumBound`](SatTseitinExpansion.lean#L153)
- [`SatTseitinExpansion.collisionBudget`](SatTseitinExpansion.lean#L165)
- [`SatTseitinExpansion.exponentAfterMerging`](SatTseitinExpansion.lean#L173)

</details>

### History multiplicity for an aligned residual

[SatTseitinFibers.lean](SatTseitinFibers.lean)

Independent retained edge columns limit the aligned class to 2^(k−r) assignments. Checks charge contraction and a conditional bound with an alignment cover.

<details>
<summary>12 source declarations</summary>

- [`SatTseitinFibers.noHitParity`](SatTseitinFibers.lean#L23)
- [`SatTseitinFibers.retainedPivots_independent`](SatTseitinFibers.lean#L33)
- [`SatTseitinFibers.recoverSelected`](SatTseitinFibers.lean#L53)
- [`SatTseitinFibers.assignmentsComplete`](SatTseitinFibers.lean#L79)
- [`SatTseitinFibers.alignedFiberBound`](SatTseitinFibers.lean#L98)
- [`SatTseitinFibers.bucketSumBound`](SatTseitinFibers.lean#L123)
- [`SatTseitinFibers.canonicalFiberBound`](SatTseitinFibers.lean#L136)
- [`SatTseitinFibers.keyCountFromAlignedCovers`](SatTseitinFibers.lean#L141)
- [`SatTseitinFibers.xorSum_add`](SatTseitinFibers.lean#L159)
- [`SatTseitinFibers.xorSum_zero`](SatTseitinFibers.lean#L172)
- [`SatTseitinFibers.xorSum_single`](SatTseitinFibers.lean#L181)
- [`SatTseitinFibers.collapsedCharge`](SatTseitinFibers.lean#L200)

</details>

### Deleted edge sets and residual alignments

[SatTseitinAlignment.lean](SatTseitinAlignment.lean)

A labelled surviving component leaves only exterior deletion bits unknown. Checks the defect/product bound and a rigid Frucht collision between different deleted edge sets.

<details>
<summary>16 source declarations</summary>

- [`SatTseitinAlignment.labelledDeletionDetermined`](SatTseitinAlignment.lean#L16)
- [`SatTseitinAlignment.hiddenEncodingSound`](SatTseitinAlignment.lean#L36)
- [`SatTseitinAlignment.filterCountUnion`](SatTseitinAlignment.lean#L52)
- [`SatTseitinAlignment.alignmentDefect`](SatTseitinAlignment.lean#L67)
- [`SatTseitinAlignment.exteriorBitsFromExpansion`](SatTseitinAlignment.lean#L84)
- [`SatTseitinAlignment.alignmentClassBound`](SatTseitinAlignment.lean#L98)
- [`SatTseitinAlignment.fruchtLabelInjective`](SatTseitinAlignment.lean#L129)
- [`SatTseitinAlignment.insertOrdered_perm`](SatTseitinAlignment.lean#L149)
- [`SatTseitinAlignment.orderBy_perm`](SatTseitinAlignment.lean#L159)
- [`SatTseitinAlignment.fruchtDifferentCuts`](SatTseitinAlignment.lean#L174)
- [`SatTseitinAlignment.fruchtSameCanonicalResidual`](SatTseitinAlignment.lean#L178)
- [`SatTseitinAlignment.fruchtSortedLiteralPerm`](SatTseitinAlignment.lean#L183)
- [`SatTseitinAlignment.fruchtSortedClausePerm`](SatTseitinAlignment.lean#L186)
- [`SatTseitinAlignment.fruchtNoPropagation`](SatTseitinAlignment.lean#L189)
- [`SatTseitinAlignment.fruchtAlignmentDefect`](SatTseitinAlignment.lean#L198)
- [`SatTseitinAlignment.fruchtConnectedPaths`](SatTseitinAlignment.lean#L211)

</details>

### Robust asymmetry and restricted embeddings

[SatTseitinRobustAlignment.lean](SatTseitinRobustAlignment.lean)

Checks the defect-to-moved-support reduction, anchored weighted count, and why that upper estimate alone exhausts the cubic history budget.

<details>
<summary>19 source declarations</summary>

- [`SatTseitinRobustAlignment.supportFromDefect`](SatTseitinRobustAlignment.lean#L7)
- [`SatTseitinRobustAlignment.supportFromResidual`](SatTseitinRobustAlignment.lean#L15)
- [`SatTseitinRobustAlignment.anchoredLength`](SatTseitinRobustAlignment.lean#L46)
- [`SatTseitinRobustAlignment.anchoredOrderExists`](SatTseitinRobustAlignment.lean#L58)
- [`SatTseitinRobustAlignment.sumLengths`](SatTseitinRobustAlignment.lean#L91)
- [`SatTseitinRobustAlignment.extensionsBound`](SatTseitinRobustAlignment.lean#L101)
- [`SatTseitinRobustAlignment.extensionsCover`](SatTseitinRobustAlignment.lean#L118)
- [`SatTseitinRobustAlignment.fixedSupportBound`](SatTseitinRobustAlignment.lean#L143)
- [`SatTseitinRobustAlignment.smallSupportsCover`](SatTseitinRobustAlignment.lean#L183)
- [`SatTseitinRobustAlignment.smallSupportsSound`](SatTseitinRobustAlignment.lean#L202)
- [`SatTseitinRobustAlignment.factorWeight`](SatTseitinRobustAlignment.lean#L224)
- [`SatTseitinRobustAlignment.supportWeightCount`](SatTseitinRobustAlignment.lean#L234)
- [`SatTseitinRobustAlignment.sumCompare`](SatTseitinRobustAlignment.lean#L249)
- [`SatTseitinRobustAlignment.actualAlignmentBound`](SatTseitinRobustAlignment.lean#L261)
- [`SatTseitinRobustAlignment.connectedResidualAlignmentBound`](SatTseitinRobustAlignment.lean#L274)
- [`SatTseitinRobustAlignment.alignmentAndDeletionBound`](SatTseitinRobustAlignment.lean#L329)
- [`SatTseitinRobustAlignment.keysWithRobustAlignmentBudget`](SatTseitinRobustAlignment.lean#L340)
- [`SatTseitinRobustAlignment.supportWeightLower`](SatTseitinRobustAlignment.lean#L353)
- [`SatTseitinRobustAlignment.cubicEstimateLimit`](SatTseitinRobustAlignment.lean#L371)

</details>

### Boundary constraints and injectivity

[SatTseitinBoundarySupports.lean](SatTseitinBoundarySupports.lean)

Rejects infeasible moved supports and gives (d−1)^j embeddings per anchored support. Only the empty support passes through size three on the checked fixture.

<details>
<summary>22 source declarations</summary>

- [`SatTseitinBoundarySupports.commonNeighborUnique`](SatTseitinBoundarySupports.lean#L9)
- [`SatTseitinBoundarySupports.forcedByTwoAnchors`](SatTseitinBoundarySupports.lean#L25)
- [`SatTseitinBoundarySupports.forcedByOccupiedNeighbors`](SatTseitinBoundarySupports.lean#L38)
- [`SatTseitinBoundarySupports.actualSupportPasses`](SatTseitinBoundarySupports.lean#L58)
- [`SatTseitinBoundarySupports.candidatesBound`](SatTseitinBoundarySupports.lean#L110)
- [`SatTseitinBoundarySupports.anchorCandidate`](SatTseitinBoundarySupports.lean#L125)
- [`SatTseitinBoundarySupports.predecessorCandidate`](SatTseitinBoundarySupports.lean#L133)
- [`SatTseitinBoundarySupports.sumLe`](SatTseitinBoundarySupports.lean#L152)
- [`SatTseitinBoundarySupports.extensionsBound`](SatTseitinBoundarySupports.lean#L162)
- [`SatTseitinBoundarySupports.traceIncluded`](SatTseitinBoundarySupports.lean#L184)
- [`SatTseitinBoundarySupports.alignmentsOnSupport`](SatTseitinBoundarySupports.lean#L195)
- [`SatTseitinBoundarySupports.withPredecessors_length`](SatTseitinBoundarySupports.lean#L228)
- [`SatTseitinBoundarySupports.annotatedTrace`](SatTseitinBoundarySupports.lean#L237)
- [`SatTseitinBoundarySupports.anchoredInjectiveBound`](SatTseitinBoundarySupports.lean#L317)
- [`SatTseitinBoundarySupports.sumCompare`](SatTseitinBoundarySupports.lean#L341)
- [`SatTseitinBoundarySupports.feasibleSupportBound`](SatTseitinBoundarySupports.lean#L353)
- [`SatTseitinBoundarySupports.passesB_complete`](SatTseitinBoundarySupports.lean#L368)
- [`SatTseitinBoundarySupports.fixtureTableCorrect`](SatTseitinBoundarySupports.lean#L401)
- [`SatTseitinBoundarySupports.commonListUnique`](SatTseitinBoundarySupports.lean#L406)
- [`SatTseitinBoundarySupports.fixtureIntersection`](SatTseitinBoundarySupports.lean#L415)
- [`SatTseitinBoundarySupports.fixtureSmallSupports`](SatTseitinBoundarySupports.lean#L421)
- [`SatTseitinBoundarySupports.fixtureSmallAlignment`](SatTseitinBoundarySupports.lean#L429)

</details>
