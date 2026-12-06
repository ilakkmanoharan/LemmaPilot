# What LemmaPilot has verified about P versus NP

By Ilakkuvaselvi Manoharan · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

A SAT solver branches on a variable, simplifies the two resulting formulas, and can reuse an earlier answer when two branches reach the same residual. Where this saves work depends on the order, the cache key, and what it costs to establish a valid match. Lean verifies useful bounds for a supplied fixed order and for a supplied narrow decomposition. The checked examples also show that a poor order or a coarse proof model can force very different costs.

The pigeonhole results illustrate why the inference rules matter. The unary family needs exponential DAG-resolution and RUP clause-addition counts under the checked models, while it has a polynomial Cook-style DRAT refutation. Tseitin examples illustrate a different effect: two search paths can produce the same labelled parity constraints even when the original graph is asymmetric.

The latest milestone concerns the exact Cook–Levin model. Lean verified a polynomial-time machine that reads the original NP witness bound, rejects overlong witnesses before running the original verifier, clears scratch on rejection, and passes the exact input on the allowed path. Empty input uses a fixed language answer with the empty witness.

The checked equality theorem still needs a polynomial-time translation of the dense tableau into the chosen 3-SAT encoding and a polynomial-time 3-SAT decider. The paper records the original hypotheses, the verified cases and counterexamples, the evidence from earlier notes and videos, and the separate Left to Solve credit status.

[Preprint and companion archive on SciLayer](https://sci-layer.vercel.app/articles/lemmapilot-p-versus-np-research)
