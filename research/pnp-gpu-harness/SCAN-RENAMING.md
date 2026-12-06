# Renaming and asymmetric tags in the scan-order family

Ilakkuvaselvi Manoharan · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

For the original connected family, all complete selector assignments have the same residual up to sign-preserving renaming. Independently swap the two endpoints in each selector gadget where the assignments differ. This preserves even the order of clauses and literals. Lean checks this in `ScanRename.allCompleteRename`.

The modified family gives the left and right endpoints for zero-based selector index i respectively 2i+3 and 2i+4 fresh leaves. A leaf contributes the binary clause (¬endpoint ∨ leaf). An always-present positive ternary clause joins each endpoint to its shared variable and the core. Every new clause is selector-free. Every new leaf clause shares its endpoint with the ternary link even when the endpoint is absent from the surviving marker, and the link shares a variable with the anchor. Lean checks the clause widths, these incidences, and the injectivity of the tag degrees.

## Renaming argument and Lean scope

Count negative occurrences at each variable. Every original core variable has at most two negative occurrences, each unassigned selector has one, and each tag leaf has zero. The endpoints have pairwise different counts, all at least three. Consequently a sign-preserving CNF isomorphism must fix the endpoint with each given tag degree, even if clauses and literals are reordered. The only positive binary occurrence of an endpoint is in its selected marker: its link is ternary, its fan uses it negatively, and the unassigned selector's markers occur in ternary clauses. Reading the two positive-binary flags therefore recovers each selector's partial value. The tags use quadratically many clauses and fresh variables, so standard explicit variable numbering has polynomial length.

`AsymmetricScan.profilesDetermineState` checks the final state-recovery step from an alignment preserving these profiles. To obtain a fully formal exponential lower bound for renaming keys, Lean still needs the concrete occurrence-count lemmas, their invariance under a CNF isomorphism, and the renaming-aware trace theorem. The reasoning above is a direct mathematical argument for the fixed selector-first policy, not a Lean-checked end-to-end bound. Its scope excludes additional simplifications such as pure-literal elimination and clause learning.
