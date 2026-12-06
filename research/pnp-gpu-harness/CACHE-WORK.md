# Scheduling and residual-cache work in 3-SAT search

Ilakkuvaselvi Manoharan · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416) · December 5, 2026

The experiment compares fixed and maximum-occurrence splitting on three pigeonhole formulas encoded at width at most three and three seeded random 3-CNFs. Each splitter runs with no cache, exact residual memoization by linear scan, and exact residual memoization by a binary trie. The simulator charges request dispatch and retirement, child submission and joining, formula scans, unit tests, ranking, key encoding, and cache traversal and allocation. This is a serialized accounting experiment in abstract work units. A GPU implementation would also have to account for transfers, contention, synchronization, and concurrent misses.

On the 93-clause six-pigeons/five-holes encoding, occurrence-first splitting without memoization uses 599 requests and 484,013 charged units. Linear-scan memoization uses 389 requests with 47 hits and costs 11,166,105 units. The trie preserves those requests and hits and brings the cost to 779,428 units. The trie reduces cache overhead substantially. On this fixture, the uncached search still uses the fewest charged units of those three policies.

The keys preserve variable labels and clause order. The trie encodes these exact keys as bits. The simulator installs completed entries. A nonterminal split on an occurring variable reduces the number of literals, so the serial search cannot encounter its own unfinished key along its current recursion chain. Parallel workers could encounter the same unfinished key on different branches. They would need to coordinate to get the one-expansion-per-key bound.

In [CacheWork.lean](CacheWork.lean), for an abstract run with at most two children per fresh key, a pool of K keys, local-work ceiling L per request, comparison ceiling C per comparison, and scheduling ceiling S per request, the sum of work and scheduling is bounded by (1 + 2K)(L + KC + S). If K is at most (n+1)² and both L+S and C are at most c(n+1)², this is bounded by 6c(n+1)⁶. The theorem uses the existing abstract cache accounting and leaves the pool bound and cost ceilings as premises. Establishing a polynomial bound for arbitrary 3-SAT, and relating an implementation and GPU scheduler to the model, remain open.

Run `python3 memoize.py | diff - memoized-results.csv` and `LEAN=/path/to/lean ./check-work.sh` with Lean 4.33.1. The CSV contains all 36 runs.
