"""Compare two split orders after replacing the core with width-three PHP."""

import csv
import sys

from memoize import Search, pigeonhole


def decorate(core, selectors, selectors_first):
    """Build the bridged formula from CoreReplacement with numbered variables."""
    offset = selectors if selectors_first else 0
    clauses = [tuple(lit + offset if lit > 0 else lit - offset for lit in clause)
               for clause in core]
    next_variable = max(abs(lit) for clause in clauses for lit in clause) + 1
    hub = next_variable
    clauses.append((hub, 1 + offset))
    next_variable += 1

    for i in range(selectors):
        if selectors_first:
            selector = i + 1
        else:
            selector = next_variable
            next_variable += 1
        shared, left, right = range(next_variable, next_variable + 3)
        next_variable += 3
        clauses.extend(((selector, shared, left), (-selector, shared, right),
                        (shared, hub), (left, shared, hub), (right, shared, hub)))
        for endpoint, degree in ((left, 2 * i + 3), (right, 2 * i + 4)):
            for _ in range(degree):
                clauses.append((-endpoint, next_variable))
                next_variable += 1
    return tuple(clauses)


def connected(formula):
    """Test connectivity in the primal variable graph."""
    neighbors = {}
    for clause in formula:
        variables = set(map(abs, clause))
        for variable in variables:
            neighbors.setdefault(variable, set()).update(variables)
    pending = [next(iter(neighbors))]
    seen = set(pending)
    while pending:
        for neighbor in neighbors[pending.pop()] - seen:
            seen.add(neighbor)
            pending.append(neighbor)
    return len(seen) == len(neighbors)


def main():
    output = csv.writer(sys.stdout, lineterminator="\n")
    output.writerow(("core", "selectors", "policy", "clauses", "requests", "expansions"))
    for holes in (3, 4, 5):
        core = pigeonhole(holes)
        for first in (False, True):
            for selectors in ((0, 2, 4) if first else (0, 2, 4, 16, 32)):
                formula = decorate(core, selectors, first)
                assert all(2 <= len(clause) <= 3 for clause in formula)
                assert connected(formula)
                bits = max(abs(lit) for clause in formula for lit in clause).bit_length()
                search = Search(adaptive=False, memo="", bits=bits)
                assert search.solve(formula) is False
                output.writerow((f"php-{holes + 1}-{holes}", selectors,
                                 "selector-first" if first else "core-first",
                                 len(formula), search.ledger["requests"],
                                 search.ledger["expansions"]))


if __name__ == "__main__":
    main()
