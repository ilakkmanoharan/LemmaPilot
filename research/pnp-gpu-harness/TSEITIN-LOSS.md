# Contraction loss and residual alignments

Ilakkuvaselvi Manoharan · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

Let D be the graph on all original vertices consisting of the deleted edge occurrences. Keep each retained vertex in a singleton bucket and contract each detached component to one bucket. Let N be the number of original vertices, B the number of buckets, and c(D) and c(D/buckets) the two component counts. Parallel edges and loops remain distinct edge occurrences. Lean proves that contraction cannot increase the component count and that the exact change in forest nullity is
[
q(D/\text{buckets})-q(D)=(N-B)-(c(D)-c(D/\text{buckets})).
]
In particular, if v vertices belong to d detached components, the extra nullity is at most v−d.

The sharper formulation avoids paying for all identifications automatically. Choose a spanning tree of the remaining edges inside each detached component and let T be their union. Then the nullity of the contracted deleted graph is exactly the nullity of D ∪ T on the original vertices. Lean checks this by lifting paths both ways. It is now enough to bound the excess of a subgraph of the original input with k+v−d edges, where k is the number of deleted edges. A uniform local sparsity estimate for the chosen expander family could therefore replace the crude v−d charge.

The search interface gives at least 2^s keys if every surviving history has at least s+a+q₀+ℓ forks, where 2^a caps the number of alignment classes sharing a key, q₀ bounds deleted-graph nullity, and ℓ bounds the extra contraction loss. The cached history class must still meet the fixed-observed-charge conditions from the spanning-forest result.

There is also a direct rank budget. If k deletions consist of b forks and g bridge steps, and the contracted deletion graph has rank r and nullity q, then b−(a+q) = r−(a+g). Lean checks the identity with natural-number subtraction and verifies the corresponding key bound for any uniform lower bound on r. Thus a positive linear margin can be proved by showing that the contracted rank exceeds the combined bridge and alignment losses by that margin.

## Exact finite census

The census script groups the largest surviving uncharged graphs by exact graph isomorphism, using a Weisfeiler–Lehman hash only to filter comparisons. For each class it counts labelled deletion patterns and sums the number of isomorphisms to a chosen representative. Dropping the charges gives an upper bound on charge-preserving graph alignments in this census. A bound for arbitrary CNF keys additionally needs the correspondence from a CNF renaming to an incidence-graph alignment. The CSV also records the largest deleted and contracted nullity. The census uses deletion masks, including ones an adaptive run might never encounter. The results are computational checks separate from Lean.

For deletion counts 0, 1, 2, and 3 the census found respectively 1, 48, 1,128, and 17,296 distinct structural keys. Every class had exactly one labelled deletion pattern and one structural alignment. Both nullities were zero throughout; a three-edge deletion could detach one vertex.

An asymptotic family with a uniform bound on the number of admissible labelled patterns remains missing. The finite fixture cannot establish a positive linear exponent for every adaptive splitter.

Use `LEAN=/path/to/lean ./check-work.sh` with Lean 4.33.1 for the theorem checks and `PYTHONDONTWRITEBYTECODE=1 python3 tseitin_loss_fixture.py` with NetworkX to reproduce the census.
