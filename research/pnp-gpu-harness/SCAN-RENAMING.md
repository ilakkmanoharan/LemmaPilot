# Renaming and asymmetric tags in the scan-order family

Ilakkuvaselvi Manoharan · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

For the original connected family, all complete selector assignments have the same residual up to sign-preserving renaming. Independently swap the two endpoints in each selector gadget where the assignments differ. This preserves even the order of clauses and literals. Lean checks this in `ScanRename.allCompleteRename`.

The modified family gives the left and right endpoints for zero-based selector index i respectively 2i+3 and 2i+4 fresh leaves. A leaf contributes the binary clause (¬endpoint ∨ leaf). An always-present positive ternary clause joins each endpoint to its shared variable and the core. Every new clause is selector-free. Every new leaf clause shares its endpoint with the ternary link even when the endpoint is absent from the surviving marker, and the link shares a variable with the anchor. Lean checks the clause widths, these incidences, and the injectivity of the tag degrees.

## Lean-checked renaming bound

Count negative occurrences at each variable. Every original core variable has at most two negative occurrences, each unassigned selector has one, and each tag leaf has zero. The endpoints have pairwise different counts, all at least three. Consequently a sign-preserving CNF isomorphism must fix the endpoint with each given tag degree, even if clauses and literals are reordered. The only positive binary occurrence of an endpoint is in its selected marker: its link is ternary, its fan uses it negatively, and the unassigned selector's markers occur in ternary clauses. Reading the two positive-binary flags therefore recovers each selector's partial value. The tags use quadratically many clauses and fresh variables, so standard explicit variable numbering has polynomial length.

`RenamedCache.preservesProfile` checks invariance of the negative-clause count and the positive-binary flag under a bijective sign-preserving renaming and arbitrary permutations of clauses and literals. `endpointDegree`, `largeDegreeEndpoint`, and `endpointBinary` recover the concrete endpoint profiles. `alignedStates` proves that two selector histories represented by the same cache key have the same partial assignment. `exponentialRenamedKeys` then uses the recorded root and both-child selector trace to prove that the run has at least 2ⁿ keys. The trace permits a different selector order in each state, provided all selectors precede other variables and a fresh live key accounts for both children. Lean also checks a quadratic upper bound on the number of input clauses. With standard explicit numbering the encoded input is polynomial in n.

The claim uses exact CNF structure modulo sign-preserving bijections and order. Pure-literal elimination and clause learning can change that structure. The result is specific to selector-first search on this family.

Run `LEAN=/path/to/lean ./check-work.sh` using Lean 4.33.1. The runner checks the theorem and prints its axiom dependencies.
