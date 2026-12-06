# Spanning forests and renamed Tseitin keys

Ilakkuvaselvi Manoharan · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

The contracted graph in this count has one vertex per observed charge bucket and one edge occurrence per assigned edge after mapping its endpoints to their buckets. Parallel edges remain separate occurrences. Loops are allowed and contribute zero parity. A bucket can be a retained vertex or a discarded component whose total charge is known.

Lean constructs a spanning forest by starting with singleton classes and merging two classes only when an edge joins them. Before each merge, one of the two old classes defines a cut crossed by the new edge and by none of the earlier chosen edges. This cut is the pivot certificate. The formalization proves that the final classes are exactly the graph's connected components and that the selected parities are independent. For m edges, n buckets, and c components, the forest determines n−c bits. If all bucket totals are fixed for this labelled alignment, at most 2^(m−n+c) distinct histories share the alignment.

The proof also bounds the number of alignments for one **fixed labelled residual**. Relative to a reference alignment, every other charge-preserving graph alignment injects into that residual's charge-preserving automorphisms. In particular, a rigid residual has at most one alignment to a given key. For a single renamed key and several possible labelled residual patterns, Lean bounds the number of rigid alignment records by the number of admissible patterns. Root asymmetry is insufficient for asserting rigidity of those residuals.

The conditional search theorem combines the two counts. If the surviving prefix guarantees b binary forks along every history, each key has at most 2^a alignment classes, and each such class has forest nullity at most q, then the number of keys is at least 2^(b−a−q) whenever a+q ≤ b. The remaining task is to bound the number of admissible labelled patterns, residual automorphisms, and forest nullity uniformly along arbitrary adaptive traces of an explicit expander family. The result does not give a positive linear exponent without those estimates.

Run `LEAN=/path/to/lean ./check-work.sh` with Lean 4.33.1 to check the construction and bounds at trust zero.
