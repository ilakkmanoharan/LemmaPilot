# High Girth and Cache Collisions in Tseitin Search

**Ilakkuvaselvi Manoharan** · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

Research note · December 5, 2026

## Abstract

We study residual caching in exact SAT search on Tseitin formulas, with unit propagation, component decomposition, and sign-preserving renaming. Two assignments to the same fixed edge set leave identical labelled charges exactly when their disagreement has even degree at every vertex. Lean checks this equivalence and proves that all assignments on a fixed set of k edges yield 2^k labelled charge vectors when k is below the minimum nonzero cycle-space weight. A 32-vertex asymmetric cubic fixture of girth six has two distinct CNF search histories that reach an identical connected residual after unit propagation. Lean checks both traces. An exponential key lower bound against every adaptive splitter remains open.

## 1. Tseitin states and the cache model

Let G = (V, E) be a finite simple graph. Associate a Boolean variable with every edge and a charge c(v) with every vertex v. At v, require the XOR of the incident variables to equal c(v). The truth-table CNF of each equation excludes every parity-violating assignment at that vertex. An odd total charge makes the conjunction unsatisfiable since every edge occurs twice in the XOR of all equations.

Fix the edges in a subset F of E to a bit vector a. The remaining graph is G − F, and the charge is c XOR ∂_F a, where ∂_F is the binary vertex-edge incidence map. A true fixed edge flips the charges at both endpoints. A solver can split the residual CNF into components and may identify components by sign-preserving renaming and reordering clauses and literals. We analyze labelled charges and check two concrete CNF traces.

## 2. Exact collision criterion

**Theorem 1.** On a common fixed edge set F, two assignments leave the same labelled charges exactly when the edges on which they differ have even degree at every vertex.

**Proof.** Subtract the two updated charge vectors over the binary field. The original charge cancels, leaving ∂_F(a XOR b). At each vertex this is the parity of the incident disagreement edges. Equality holds exactly when all these parities vanish.

The disagreement lies in the binary cycle space. Every nonempty even simple graph contains a cycle: the last vertex of a longest simple path has positive even degree and a second neighbor earlier on the path. Conversely, every cycle has even degree at every vertex. Thus the minimum nonzero cycle-space weight is the girth g. A forest has no nonempty even support.

**Corollary 2.** Fix k < g edges. All 2^k assignments give different labelled charges. On a shortest cycle at k = g, its all-zero and all-one assignments give identical charges. Even for larger fixed sets, a pair of assignments with fewer than g disagreements cannot collide.

Lean verifies the collision equivalence on edge lists, the minimum disagreement under the even-support distance hypothesis, the exact count below that distance, and the zero boundary of closed walks. The graph argument above identifies the checked distance hypothesis with ordinary girth for simple graphs.

## 3. Fixed cuts, expansion, and adaptive search

For a prescribed F there is an exact count beyond the girth threshold. Let κ(F) count the components of (V, F), including isolated vertices. The incidence-map image has 2^(|V| − κ(F)) elements. Every image vector has even parity on each component. Conversely, choose a spanning forest and set each leaf edge to match the target degree parity at its leaf. Remove that leaf and adjust its parent. The final root condition holds by even parity of the component target. This realizes every even target and proves the count. Lean checks leaf-pivot injectivity for a supplied forest order. The full rank count here is a mathematical derivation.

At maximum degree d, at least 2|F|/d vertices are incident to F, and a nontrivial component contributes at least half its vertices to the rank. Thus the rank is at least |F|/d, giving exponentially many labelled possibilities at a prescribed linear-size cut. The Moore bound gives g = O(log |V|) for fixed-degree regular graphs of degree at least three, so the collision-free guarantee up to girth yields only a polynomial-size count [2].

Expansion controls a separate quantity. If every vertex set U of at most half the vertices has at least h|U| boundary edges, deleting k < h|V|/2 edges leaves a unique component with more than half the vertices. Otherwise summing the component boundaries gives h|V| ≤ 2k. Its complement has at most k/h vertices because all its boundary edges were deleted. This argument counts propagation deletions too. A large component alone gives no count of live branches or renaming-distinct keys. Previous Tseitin lower bounds for regular resolution and OBDDs concern different proof models [1].

## 4. An asymmetric cubic fixture

The companion script checks a fixed connected graph on 32 vertices and 48 edges. Its girth is six, its only automorphism is the identity, and its second-largest adjacency eigenvalue is approximately 2.453119. The spectral measurement is numerical and applies to this finite graph.

Put the odd charge at vertex 0. Take the cycle (3, 4, 6, 5, 31, 16, 3). Fixing its first five edges gives 32 distinct labelled charge vectors. Fixing all six gives 32 vectors among 64 assignments. The histories setting all six edges to zero or all six to one force the same six spokes false and reach exactly the same labelled CNF. Lean checks each CNF assignment and verifies that every forced assignment is backed by its unit clause. The final CNF has no units or empty clauses. The companion script checks that the corresponding graph has one nonempty component with 36 edges on 26 vertices.

## 5. What remains for an all-policy lower bound

A lower bound must count states actually submitted to the cache after propagation and decomposition. A prescribed cut may be avoided by adaptive splitting. Even when a large component survives, its possible charge vectors may collapse under renaming or disappear when a different component settles the branch. Root asymmetry controls automorphisms of the input graph. The relevant symmetries for the cache concern the surviving residual graphs, and cycle-space equality can merge histories even with fixed names. The present results leave the exponential all-policy cache bound and P versus NP open.

## Reproduction and references

- [Lean sources and kernel checker](https://github.com/ilakkmanoharan/LemmaPilot/pull/2). Use Lean 4.33.1 with the repository checker. Relevant declarations include charge_collision_iff, below_distance_count, closed_walk_even, and fixtureCNFCollision.
- [LemmaPilot P = NP research page](https://ilakk-manoharan.vercel.app/projects/lemmapilot/p-versus-np).
- [1] Dmitry Itsykson, Artur Riazanov, and Petr Smirnov. [Tight Bounds for Tseitin Formulas](https://doi.org/10.4230/LIPIcs.SAT.2022.6). SAT 2022.
- [2] Pedro Paredes. [Spectrum Preserving Short Cycle Removal on Regular Graphs](https://doi.org/10.4230/LIPIcs.STACS.2021.55). STACS 2021.
