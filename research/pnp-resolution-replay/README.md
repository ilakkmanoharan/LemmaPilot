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
