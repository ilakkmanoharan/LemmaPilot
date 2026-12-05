"""Compare component decomposition and exact sign-preserving CNF renaming.

The branching priority is held fixed to isolate the cache and decomposition
changes. Uses the canonical CNF and unit propagation from neural_exact_cache.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import permutations, product
import argparse
import random

from neural_exact_cache import CONFLICT, canonical, instance, propagate, restrict


def anchored_instance(size, seed):
    """Connected family matching the signed occurrence signatures in Lean."""
    clauses = []
    roles = {}

    def fresh(role):
        variable = len(roles) + 1
        roles[variable] = role
        return variable

    hub = fresh("hub")
    a, b = fresh("conflict"), fresh("conflict")
    clauses.append((hub, a))
    clauses.extend((sa * a, sb * b) for sa, sb in product((-1, 1), repeat=2))
    for i in range(size):
        x, anchor, marker = fresh("selector"), fresh("anchor"), fresh("marker")
        clauses.extend(((hub, anchor), (x, anchor, marker), (-x, -anchor, marker)))
        clauses.extend((-anchor, fresh("tag")) for _ in range(4 + 2 * i))
    labels = list(roles)
    random.Random(seed).shuffle(labels)
    renaming = dict(zip(roles, labels))
    return rename(clauses, renaming), {renaming[v]: role for v, role in roles.items()}


def rename(formula, renaming):
    return canonical(tuple(sorted((1 if l > 0 else -1) * renaming[abs(l)] for l in c))
                     for c in formula)


def components(formula):
    """Return the variable-incidence components, smallest first."""
    incident = defaultdict(list)
    for index, clause in enumerate(formula):
        for lit in clause:
            incident[abs(lit)].append(index)
    unseen = set(range(len(formula)))
    found = []
    while unseen:
        todo = [unseen.pop()]
        indices = []
        variables = set()
        while todo:
            index = todo.pop()
            indices.append(index)
            for lit in formula[index]:
                variable = abs(lit)
                if variable in variables:
                    continue
                variables.add(variable)
                for other in incident[variable]:
                    if other in unseen:
                        unseen.remove(other)
                        todo.append(other)
        found.append((len(variables), tuple(sorted(formula[i] for i in indices))))
    return [clauses for _, clauses in sorted(found)]


def rank_signatures(signatures):
    ranks = {signature: rank for rank, signature in enumerate(sorted(set(signatures.values())))}
    return {v: ranks[signature] for v, signature in signatures.items()}


def canonical_component(formula):
    """Exact canonical form, with exhaustive search only in unresolved classes.

    A degree-one variable is represented by a signed leaf token. Such tokens
    may be independently matched within the corresponding clause. Other
    variables are grouped by invariant colour refinement, then all their
    labelings within each final colour class are examined.
    """
    signed_counts = defaultdict(Counter)
    incidence = defaultdict(list)
    for clause in formula:
        for lit in clause:
            v = abs(lit)
            sign = int(lit > 0)
            signed_counts[v][sign] += 1
            incidence[v].append((sign, tuple(other for other in clause if other != lit)))
    colors = rank_signatures({v: (counts[0], counts[1]) for v, counts in signed_counts.items()})
    while True:
        signatures = {
            v: (colors[v], tuple(sorted(
                (sign, tuple(sorted((colors[abs(lit)], int(lit > 0)) for lit in neighbors)))
                for sign, neighbors in entries)))
            for v, entries in incidence.items()
        }
        refined = rank_signatures(signatures)
        if refined == colors:
            break
        colors = refined

    groups = defaultdict(list)
    for v, entries in incidence.items():
        if len(entries) > 1:
            groups[colors[v]].append(v)
    positions = [groups[color] for color in sorted(groups)]

    def labelings(index, prefix):
        if index == len(positions):
            yield prefix
        else:
            for ordering in permutations(positions[index]):
                yield from labelings(index + 1, prefix + ordering)

    def encode(ordering):
        labels = {v: i + 1 for i, v in enumerate(ordering)}
        return tuple(sorted(tuple(sorted((labels.get(abs(l), 0), int(l > 0)) for l in c))
                            for c in formula))

    return min(encode(ordering) for ordering in labelings(0, ()))


def orbit_key(parts):
    # Disconnected components can be canonically sorted without solving them.
    return tuple(sorted(canonical_component(component) for component in parts))


@dataclass
class Counts:
    probes: int = 0
    misses: int = 0
    hits: int = 0
    units: int = 0
    split_components: int = 0


def solve(formula, roles, split_components, up_to_renaming):
    counts = Counts()
    memo = {}
    priority = {"selector": 2, "conflict": 1}

    def visit(formula):
        f = propagate(formula, counts)
        counts.probes += 1
        parts = components(f) if f and (split_components or up_to_renaming) else []
        key = orbit_key(parts) if up_to_renaming else f
        if key in memo:
            counts.hits += 1
            return memo[key]
        counts.misses += 1
        if f == CONFLICT:
            result = False
        elif not f:
            result = True
        elif split_components and len(parts) > 1:
            counts.split_components += 1
            result = all(visit(part) for part in parts)
        else:
            variables = {abs(l) for c in f for l in c}
            v = max(variables, key=lambda ident: (priority.get(roles[ident], 0), -ident))
            result = visit(restrict(f, v)) or visit(restrict(f, -v))
        memo[key] = result
        return result

    return visit(formula), counts


def check_keys():
    """Exercise arbitrary renamings and all selector completions at n=4."""
    for make, expected in ((instance, 1), (anchored_instance, 16)):
        f, roles = make(4, 71)
        variables = list(roles)
        replacement = [v + 100 for v in variables]
        random.Random(807).shuffle(replacement)
        assert orbit_key(components(f)) == orbit_key(components(rename(f, dict(zip(variables, replacement)))))
        selectors = [v for v in variables if roles[v] == "selector"]
        keys = set()
        for signs in product((-1, 1), repeat=4):
            residual = f
            for v, sign in zip(selectors, signs):
                residual = restrict(residual, sign * v)
            keys.add(orbit_key(components(residual)))
        assert len(keys) == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sizes", nargs="+", type=int, default=[4, 6, 8])
    sizes = parser.parse_args().sizes
    if any(n < 1 for n in sizes):
        parser.error("sizes must be positive")
    check_keys()
    print("family,mode,n,probes,misses,hits,component_splits")
    for family, make in (("disconnected", instance), ("anchored", anchored_instance)):
        for n in sizes:
            f, roles = make(n, 790 + n)
            for mode, decompose, rename_keys in (
                ("exact", False, False), ("components", True, False),
                ("rename", False, True), ("both", True, True)
            ):
                sat, counts = solve(f, roles, decompose, rename_keys)
                assert not sat
                if family == "anchored":
                    assert counts.split_components == 0 and counts.misses == 2 ** (n + 1)
                print(family, mode, n, counts.probes, counts.misses, counts.hits,
                      counts.split_components, sep=",")


if __name__ == "__main__":
    main()
