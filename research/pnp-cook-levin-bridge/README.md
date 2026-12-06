# Cook–Levin bridge for Left to Solve’s P versus NP model

Checked December 5, 2026 with Lean 4.33.1 against Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The bridge imports the pinned
`FormalConjecturesForMathlib.Computability.Complexity` definitions directly.
The [pinned problem declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Millennium/PvsNP.lean#L45)
states `P ≠ NP` in these definitions. The checker builds the complexity
dependency and checks its literal negation `¬ (P ≠ NP)` under the premises
below. It does not import the conjecture stub.

| Checked declaration | Scope |
| --- | --- |
| `PvsNP.tm2ComputableInPolyTime_comp` | Polynomial-time composition for Mathlib's TM2 machines. Ported from Joshua Tan. |
| `ComplexityTheory.P_subset_NP'` | Every language in the pinned `P` belongs to the pinned `NP`. Replayed from AItoBit. |
| `PvsNP.cook_levin` | Port of Tan’s full NP-completeness proof for the original tagged verifier model and dense SAT bitstream to the pinned Lean and Mathlib versions. |
| `tableauVerifierInputRecode` | Connects the bit recoding theorem to the actual tagged input encoding of the ported tableau. |
| `threeSATHardFromTableau`, `equalityFromTableau` | Reuse the ported tableau theorem with two explicit machine-level adapters and, for equality, a polynomial-time 3-SAT decider. |
| `reducesTrans`, `polytimeOfReduction` | Closure under composition and under polynomial-time many-one reductions using the canonical encodings. |
| `satLanguage_encoded` | SAT semantics for canonical encodings of lists of clauses of signed natural-number variables. `ThreeSAT` accepts clauses of width at most three. |
| `verifierInputRecode`, `verifierInputLength` | Symbolwise recoding of a tagged word with a witness separator agrees with the pinned verifier encoding. The result has exactly `6 * x.length + 1 + 3 * w.length` bits. |
| `equalityFromThreeSAT` | If this `ThreeSAT` is NP-hard and belongs to `P`, then `P = NP`. |
| `negTargetFromCNF` | If `CNFSAT` is NP-hard, reduces to `ThreeSAT`, and `ThreeSAT ∈ P`, then `¬ (P ≠ NP)`. |

The inspected declarations report only `propext`, `Classical.choice`,
and `Quot.sound`. The premises of the conditional results are explicit Lean hypotheses.

## Verifier adapter progress

Lean 4.33.1 checked these additional declarations on December 5, 2026.
All audited declarations report `propext`, `Classical.choice` and
`Quot.sound`.

| Checked declaration | Scope |
| --- | --- |
| `TaggedRecoder.recoder`, `verifierRecoder` | A three-stack TM2 machine converts the actual tagged pair to the pinned verifier input in at most `4 * n + 2` transitions for `n` tagged symbols. This bound is for the recoder itself. |
| `transportCheckingRelation` | Composing the recoder with any polynomial-time pinned verifier gives a polynomial-time machine for the same checking relation in the tableau encoding. |
| `boundedVerifierLanguage` | The guarded relation recognizes the same language under a power cap. It applies the original bound on nonempty instances and uses the fixed decision bit and empty certificate on the empty instance. |
| `UnaryHorner.evalPolynomialRun` | With the input length preloaded as a unary counter, a finite TM2 counter program evaluates any fixed natural-coefficient polynomial in a polynomial number of transitions. It preserves the witness counter. |
| `UnaryCompare.compareCounts` | A TM2 machine checks whether the second unary count is at most the first in at most `2 * n + 1` transitions for `n` encoded input bits. |
| `verifierTransportOfBoundedComputable` | A polynomial-time machine for the full guarded Boolean relation suffices for `VerifierTransport`. |

## Integrated TM2 witness gate

`TaggedWitnessGate.dispatchWithinPolynomial` checks a single finite TM2
machine prefix on the actual tagged pair encoding. The machine reads both
lengths, preserves the verifier's encoded pair in reverse on a buffer,
evaluates the original witness polynomial, compares the lengths, and reaches
the selected continuation. The reject continuation is selected exactly when
`w.length > p.eval x.length`. In `dispatchGate`, the gate's duration and
result are fixed independently of the two continuation programs. The bound
in `dispatchWithinPolynomial` is a polynomial in the tagged input length.

| Checked declaration | Scope |
| --- | --- |
| `WitnessGate.boundedGate` | Runs evaluation and destructive unary comparison in the same program on preloaded counters. |
| `TaggedWitnessGate.loadTagged` | Loads the argument and witness lengths and recodes the original input, in `x.length + w.length + 2` transitions. |
| `TaggedWitnessGate.dispatchWithinPolynomial` | Bundles the parser, evaluator, comparison and dispatch as one finite TM2 machine prefix. |
| `TaggedWitnessGate.overlongHalts` | With the concrete reject handler, overlong inputs halt in polynomial time with scratch data still present. |

## End-to-end verifier transport

`CommandVerifier.verifierTransport` discharges the input adapter for the
pinned Formal Conjectures model. The composite machine runs two checked
programs.

- `GateCommand.commandMachine` reads the actual tagged encoding, runs the
  witness bound check, clears all scratch, and outputs either a forward
  command with the recoded payload in its original order or a fixed-answer
  command. For an empty input, the fixed language bit is returned only for
  the empty witness.
- `CommandVerifier.executeMachine` sends a forward command's exact payload
  to the original verifier state and stacks. A fixed-answer command halts
  in one transition with the canonical singleton output and all other
  stacks empty. No step of the original verifier executes on that path.

`CommandVerifier.guardedTableauVerifier` composes the two machines using
the checked polynomial-time TM2 composition theorem.
`CommandVerifier.equalityFromGuardedTableau` uses this verifier adapter
to derive `P = NP` from `DenseToThree` and `ThreeSAT ∈ P`. The new
declarations were checked under Lean 4.33.1 on December 5, 2026 and report
only `propext`, `Classical.choice` and `Quot.sound`.

## Remaining proof obligation

The Cook–Levin bridge still needs `DenseToThree`, a polynomial-time TM2
conversion from Tan's dense SAT bitstream to the concrete width-three
encoding with satisfiability preserved on every bitstring. The equality
theorem also assumes a polynomial-time 3-SAT decider.

## Reproduce

Use Lean and Lake 4.33.1 on `PATH`, with the pinned Mathlib dependencies
available in the Formal Conjectures checkout. The script checks the source
revisions and hashes, builds the necessary modules, applies the composition and tableau compatibility
patches in a temporary directory and runs Lean with `--trust=0`.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git /tmp/formal-pnp
git -C /tmp/formal-pnp checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git clone https://github.com/JoshuaTan42/millennium-cook-levin.git /tmp/tan-cook-levin
git -C /tmp/tan-cook-levin checkout 879c4835640119ad009abeb62ebd7a96f87eb9e8
git -C /tmp/tan-cook-levin submodule update --init LeanMillenniumPrizeProblems
curl -fLsS https://raw.githubusercontent.com/AItoBit/p-subset-np/beaeee15c37af6efac518426e117861c00ff3acc/PSubsetNP.lean \
  -o /tmp/PSubsetNP.lean
./research/pnp-cook-levin-bridge/check.sh /tmp/formal-pnp /tmp/tan-cook-levin /tmp/PSubsetNP.lean
```

The compatibility patches adapt [Joshua Tan’s Apache-2.0 proof](https://github.com/JoshuaTan42/millennium-cook-levin/blob/879c4835640119ad009abeb62ebd7a96f87eb9e8/Comp.lean).
The tableau patch also adapts the finite encoding API from the [pinned LeanMillenniumPrizeProblems model](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/603053dc267cf3efe422f438eb78098c0ececd6f/Problems/PVersusNP/Millennium.lean).
The external P-in-NP dependency is [AItoBit’s P-in-NP proof](https://github.com/AItoBit/p-subset-np/blob/beaeee15c37af6efac518426e117861c00ff3acc/PSubsetNP.lean).
