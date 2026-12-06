# Odd Tseitin cores and detached-component parity

Ilakkuvaselvi Manoharan · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

This experiment uses the odd Tseitin formula itself as the contradiction. It removes the easy contradictory core and the selector padding from the previous construction. Lean checks that the parity CNF is unsatisfiable for any finite vertex list with no duplicates, covered edges, and odd total charge. It also checks that cubic incidence gives clauses of width three. The existing 32-vertex cubic fixture is an instance. An independent fixture script verifies connectivity, girth six and one graph automorphism. This finite check does not supply an asymptotic expander family.

The existing two histories on that fixture assign opposite values around a cycle, follow the checked propagation steps, and leave the exact same labelled residual. Thus the fixed root's asymmetry, even with girth six, is insufficient for injectivity of history-to-key maps. That collision is compatible with an exponential number of keys.

## A stronger conditional count within a fixed alignment

Previously, a fixed alignment used observed charges on retained vertices to recover selected history bits. The new interface can also use the charge totals of discarded even components. Partition the original vertices into buckets, for example singleton buckets for kept vertices and one bucket for each discarded component. After contracting each edge to its endpoint buckets, suppose m selected edges admit an ordered sequence of pivots on buckets with known totals. A pivot is incident to its own selected edge and to none of the later selected edges. For a fixed alignment, fixing the remaining q edge bits then determines the m selected bits. Lean checks that such a history class contains at most 2^q distinct histories.

The condition that a bucket total is known must be justified by the surviving search history. For a detached component known to be even, that total is zero. The proof counts fixed labelled alignment classes. It does not yet bound how many alignments or bucket partitions can share one renamed key, or guarantee enough pivots along every adaptive trace. Combining a uniform bound on those losses with the odd-component history count is the remaining step toward the all-splitter lower bound.

Run `LEAN=/path/to/lean ./check-work.sh` with Lean 4.33.1 to check the result and its axiom audit. The fixture verifier is available with the [high-girth research note](https://sci-layer.vercel.app/articles/high-girth-tseitin-cache).
