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

## Remaining proof obligations

The direct bridge `equalityFromTableau` takes `VerifierTransport`,
`DenseToThree`, and `ThreeSAT ∈ P`. `VerifierTransport` must turn each
pinned NP verifier into a verifier in the tableau model for the same
language. `DenseToThree` must turn the dense SAT bitstream into a string
in the canonical width-three encoding, using a TM2 machine with the raw
bitstream as input and the pinned bitstring representation as output.

The verifier adapter still needs an end-to-end halting theorem. The checked
prefix stops at a continuation label. The reject continuation must clear
scratch and emit the canonical false output. The accept continuation must
reverse and transfer the buffered bits, run the original verifier, and
account for the remaining computation. The empty-input convention of
`boundedVerifier` also needs to be implemented in the continuations.
These obligations keep `VerifierTransport` open.

The output adapter still needs a polynomial-time conversion from the dense
tableau bitstream to the concrete width-three encoding. Its proof must
preserve satisfiability and handle every input to the reduction.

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
