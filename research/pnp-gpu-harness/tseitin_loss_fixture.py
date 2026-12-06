"""Exact structural alignment and nullity census on the 32-vertex fixture."""

import csv
from itertools import combinations
from pathlib import Path
import re
import sys

import networkx as nx


def fixture():
    source = Path(__file__).resolve().parent.parent / "pnp-resolution-replay" / "SatTseitinGirth.lean"
    edges = source.read_text().split("def fixtureEdges", 1)[1].split("def fixtureCycle", 1)[0]
    return [tuple(map(int, pair)) for pair in re.findall(r"\((\d+),(\d+)\)", edges)]


def nullity(dropped, buckets):
    graph = nx.MultiGraph()
    graph.add_nodes_from(set(buckets))
    graph.add_edges_from((buckets[u], buckets[v]) for u, v in dropped)
    return len(dropped) - len(graph) + nx.number_connected_components(graph)


def census(graph, cut_size):
    classes = {}
    max_deleted = max_quotient = max_detached = 0
    for dropped in combinations(sorted(graph.edges), cut_size):
        remaining = graph.copy()
        remaining.remove_edges_from(dropped)
        components = sorted(nx.connected_components(remaining), key=lambda vs: (-len(vs), min(vs)))
        giant, *outside = components
        buckets = list(range(len(graph)))
        for component in outside:
            for v in component:
                buckets[v] = min(component)
        max_deleted = max(max_deleted, nullity(dropped, range(len(graph))))
        max_quotient = max(max_quotient, nullity(dropped, buckets))
        max_detached = max(max_detached, len(graph) - len(giant))
        shape = remaining.subgraph(giant).copy()
        # Refinement only filters exact isomorphism comparisons.
        signatures = nx.weisfeiler_lehman_subgraph_hashes(shape, iterations=8)
        colors = {v: hashes[-1] for v, hashes in signatures.items()}
        nx.set_node_attributes(shape, colors, "refinement")
        fingerprint = tuple(sorted(colors.values()))
        group = classes.setdefault(fingerprint, [])
        for entry in group:
            if nx.vf2pp_is_isomorphic(entry[0], shape, node_label="refinement"):
                entry[1] += 1
                break
        else:
            automorphisms = sum(1 for _ in nx.vf2pp_all_isomorphisms(
                shape, shape, node_label="refinement"))
            group.append([shape, 1, automorphisms])
    records = [record for group in classes.values() for record in group]
    return (sum(size for _, size, _ in records), len(records),
            max(size for _, size, _ in records), max(auto for _, _, auto in records),
            max(size * auto for _, size, auto in records),
            max_detached, max_deleted, max_quotient)


def main():
    graph = nx.Graph(fixture())
    assert set(graph.nodes) == set(range(32)) and len(graph.edges) == 48
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("deletions", "patterns", "structural_keys", "max_patterns_per_key",
                     "max_residual_automorphisms", "max_alignments_per_key",
                     "max_detached_vertices", "max_deleted_nullity", "max_contracted_nullity"))
    for k in range(4):
        writer.writerow((k, *census(graph, k)))


if __name__ == "__main__":
    main()
