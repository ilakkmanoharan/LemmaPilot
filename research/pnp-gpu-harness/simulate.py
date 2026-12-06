"""Discrete-event simulation. One task performs one split, prune, or leaf check."""
import argparse
import csv
from itertools import product
import sys


def formula(n):
    core = [tuple(enumerate(signs)) for signs in product((False, True), repeat=3)]
    return core + [((i, True), (0, True), (1, True)) for i in range(3, n)]


def rejected(clauses, assignment):
    return any(
        all(assignment[var] is not None and assignment[var] != sign for var, sign in clause)
        for clause in clauses
    )


def simulate(n, policy, workers):
    clauses = formula(n)
    order = list(range(n))
    if policy == "padding-first":
        order = order[3:] + order[:3]
    queue = [(None,) * n]
    tasks = checks = prunes = rounds = peak = 0
    for depth in range(n + 1):
        if not queue:
            break
        peak = max(peak, len(queue))
        tasks += len(queue)
        rounds += (len(queue) + workers - 1) // workers
        children = []
        for assignment in queue:
            if depth == n:
                checks += 1
                assert rejected(clauses, assignment), "Expected the UNSAT fixture"
            elif policy != "leaf-only" and rejected(clauses, assignment):
                prunes += 1
            else:
                v = order[depth]
                for value in (False, True):
                    children.append(assignment[:v] + (value,) + assignment[v + 1:])
        queue = children
    return n, len(clauses), policy, workers, tasks, checks, prunes, peak, rounds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--variables", nargs="+", type=int, default=[4, 8, 12, 16])
    parser.add_argument("--workers", nargs="+", type=int, default=[8, 256])
    args = parser.parse_args()
    if min(args.variables) < 3 or max(args.variables) > 20 or min(args.workers) < 1:
        parser.error("Use 3–20 variables and positive worker counts.")
    w = csv.writer(sys.stdout, lineterminator="\n")
    w.writerow(["variables", "clauses", "policy", "workers", "tasks", "leaf_checks",
                "prunes", "peak_frontier", "rounds"])
    for n, policy, workers in product(args.variables, ("leaf-only", "padding-first", "core-first"), args.workers):
        row = simulate(n, policy, workers)
        if policy == "leaf-only":
            assert row[4:8] == (2 ** (n + 1) - 1, 2**n, 0, 2**n)
        w.writerow(row)


if __name__ == "__main__":
    main()
