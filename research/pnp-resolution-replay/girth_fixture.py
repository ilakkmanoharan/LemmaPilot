"""Check the fixed cubic fixture independently with NetworkX and NumPy."""
import itertools

import networkx as nx
import numpy as np

EDGES = (
    (0, 8), (0, 23), (0, 29), (1, 15), (1, 24), (1, 29), (2, 7), (2, 21),
    (2, 30), (3, 4), (3, 8), (3, 16), (4, 6), (4, 19), (5, 6), (5, 9),
    (5, 31), (6, 25), (7, 11), (7, 22), (8, 18), (9, 27), (9, 28), (10, 14),
    (10, 22), (10, 24), (11, 12), (11, 23), (12, 15), (12, 28), (13, 16),
    (13, 21), (13, 28), (14, 17), (14, 26), (15, 31), (16, 31), (17, 23),
    (17, 30), (18, 20), (18, 25), (19, 20), (19, 30), (20, 27), (21, 24),
    (22, 27), (25, 26), (26, 29),
)
CYCLE = ((3, 4), (4, 6), (5, 6), (5, 31), (16, 31), (3, 16))


def signatures(edges):
    vectors = set()
    for bits in itertools.product((False, True), repeat=len(edges)):
        odd = {0}
        for edge, bit in zip(edges, bits):
            if bit:
                odd.symmetric_difference_update(edge)
        vectors.add(tuple(sorted(odd)))
    return len(vectors)


def main():
    graph = nx.Graph(EDGES)
    assert len(graph) == 32 and set(dict(graph.degree()).values()) == {3}
    assert nx.is_connected(graph) and nx.girth(graph) == 6
    automorphisms = sum(1 for _ in nx.algorithms.isomorphism.GraphMatcher(graph, graph).isomorphisms_iter())
    assert automorphisms == 1
    prefix_count, cycle_count = signatures(CYCLE[:-1]), signatures(CYCLE)
    assert prefix_count == cycle_count == 32
    remaining = set(EDGES) - set(CYCLE) - {
        (4, 19), (6, 25), (5, 9), (15, 31), (3, 8), (13, 16)
    }
    assert nx.is_connected(nx.Graph(remaining)) and len(remaining) == 36
    second = np.linalg.eigvalsh(nx.to_numpy_array(graph))[-2]
    print(f"32 vertices; 48 edges; girth 6; automorphisms {automorphisms}; second eigenvalue {second:.6f}")
    print(f"5-edge prefix: {prefix_count}/32 signatures; 6-edge cycle: {cycle_count}/64 signatures")
    print("Lean trace's residual: one connected component on 26 non-isolated vertices, 36 edges")


if __name__ == "__main__":
    main()
