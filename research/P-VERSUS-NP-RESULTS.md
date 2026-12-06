# P versus NP research results

The table summarizes what Lean verified for LemmaPilot’s route toward **P = NP**. P versus NP remains open.

| Area | Lean-verified result | Scope |
| --- | --- | --- |
| Cook–Levin verifier transport | A polynomial-time TM2 machine transports a verifier from the pinned Formal Conjectures model into the tableau model. It enforces the original witness bound, clears scratch on rejection, passes the exact payload on the in-bound path, and handles empty input. | Discharges `VerifierTransport`. |
| Conditional equality | The bridge uses Joshua Tan’s ported tableau and TM2 composition proofs and AItoBit’s proof of `P ⊆ NP` in the pinned model. Lean checked `equalityFromGuardedTableau`. | Assumes a polynomial-time, satisfiability-preserving reduction from the dense tableau encoding to 3-SAT and a polynomial-time 3-SAT decider. |
| SAT on supplied decompositions | The certificate checker, table solver, and deterministic trie joins are correct. Under a supplied valid logarithmic-width decomposition, the stated work ledgers are polynomial. Later proofs verify the encoded input pipeline and parts of the RAM execution trace, including packet reads, allocation, and index operations. | Covers the stated charges and trace components for the supplied decomposition. |
| Cache size and adaptive search | A supplied fixed order with at most `b` boundary variables gives at most `1 + 2m·2^b` tasks over `m` rounds. Selector-first search can still produce exponentially many keys after decomposition and renaming. A conflict-first split closes both branches in the anchored example. | The adaptive frontier lower bound assumes surviving, pairwise non-isomorphic residuals. |
| Resolution replay and pigeonhole | Lean checks cached-refutation replay under the stated compatibility conditions, the budget `A + (M + 1)·2^s`, and guard trimming. The unary pigeonhole family has an exponential DAG-resolution lower bound, with a corresponding replay bound. | Covers the formal resolution and replay systems. |
| RUP, RAT, and DRAT | The unary pigeonhole family has an exponential RUP clause-addition lower bound including fresh variables. Lean checks RAT soundness, a fresh-pivot projection counterexample, bounded-fan-in semantic results, and a polynomial-size Cook-style DRAT refutation with a clause-addition count. | The lower bounds and the construction have separate proof-system hypotheses. |
| Tseitin cache bounds | The checked results cover cycle-space collisions, survival of a large odd component under expansion, and bounds on aligned histories and feasible moved supports after restrictions. | A lower bound for every adaptive splitter with decomposition and renaming remains open. |

The [earlier theorem-by-theorem catalogue](pnp-resolution-replay/VERIFIED-RESULTS.md) lists **616 named theorems and 17 checked examples across 31 Lean modules**, including supporting lemmas. See the [Cook–Levin source and checker](pnp-cook-levin-bridge/README.md) and [later project notes](https://ilakk-manoharan.vercel.app/projects/lemmapilot/p-versus-np) for subsequent work.

## Left to Solve credit

On December 5, 2026, the [public contributor profile](https://lefttosolve.com/a/ilakkmanoharan) listed activity on [P ≠ NP](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP) and displayed “No proof checked yet.” The [fork draft PR](https://github.com/ilakkmanoharan/open-math-agents/pull/1) records the research. The Lean checks documented here run in LemmaPilot, independently of Left to Solve’s proof-credit process.
