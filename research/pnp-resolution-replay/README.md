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

The premise `SuperpolynomialResolution` is the external resolution lower bound.
Haken's theorem supplies this premise mathematically for the unary pigeonhole
family. The Lean development checks the transfer with the premise explicit.
It does not formalize Haken's combinatorial proof or settle P versus NP. The
bound applies to replays compiled into this resolution system.

Source: Armin Haken, *The intractability of resolution*, Theoretical Computer
Science 39 (1985), 297–308. [DOI](https://doi.org/10.1016/0304-3975%2885%2990144-6).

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

## Mechanizing the source lower bound

`SatResolutionCritical.lean` implements the critical-assignment method from
Beame and Pitassi's [Simplified and Improved Resolution Lower Bounds](https://homes.cs.washington.edu/~beame/papers/focsclause.pdf).
It checks monotone expansion, the bad-pigeon subadditivity inequality, and the
width bottleneck for arbitrary DAG resolution. The width counts distinct
positive edges. The file also checks a greedy restriction's clause-count
decrease by double counting, and preservation of clause truth under a single
fixed pigeon–hole pair.

The remaining step is to relabel each surviving grid, preserve the whole
inference trace across iterated restrictions, and combine the resulting count
with the width bottleneck. The superpolynomial replay theorem still takes its
explicit source premise.
