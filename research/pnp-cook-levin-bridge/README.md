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

## Remaining proof obligations

The direct bridge `equalityFromTableau` takes `VerifierTransport`,
`DenseToThree`, and `ThreeSAT ∈ P`. `VerifierTransport` must turn each
pinned NP verifier into a verifier in the tableau model for the same
language. `DenseToThree` must turn the dense SAT bitstream into a string
in the canonical width-three encoding, using a TM2 machine with the raw
bitstream as input and the pinned bitstring representation as output.

Tan’s Cook–Levin theorem uses a tagged finite verifier alphabet, a power bound
on witness length, and a dense SAT bitstream. The pinned model uses a binary
encoding of the pair and an arbitrary polynomial bound on witness length.
The recoding equality above is a list theorem. The adapter still needs a TM2
construction with a polynomial runtime bound. It also needs a verifier
that rejects witnesses longer than the original polynomial limit, even when
the tableau allows a larger limit. Enlarging the limit alone can change
which instances are accepted. The dense tableau output then needs a
polynomial-time conversion to the concrete width-three encoding, with
equisatisfiability and behavior on invalid input proved as part of the reduction.

One way to avoid translating arbitrary certificate polynomials into Tan’s
power-bound statement is to parameterize the tableau witness region by the
actual polynomial bound and re-prove the generator and acceptance lemmas
for that parameter. This is an open porting step.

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
