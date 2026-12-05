"""Compare bottom-up scan and indexed joins with the existing neural solver."""
from dataclasses import dataclass
from itertools import product
import json
from statistics import median
from time import perf_counter_ns

from neural_dimacs_solver import solve
from neural_exact_cache import canonical, train


@dataclass(frozen=True)
class Stage:
    bag: tuple
    clauses: tuple


def parity_clause(variables, parity):
    """Clauses excluding every assignment of the wrong parity."""
    return tuple(
        tuple(-v if bit else v for v, bit in zip(variables, bits))
        for bits in product((False, True), repeat=len(variables))
        if (sum(bits) % 2) != parity
    )


def instances(size):
    for unsat in (False, True):
        ring = [
            Stage(tuple(sorted({1, v, v + 1})), parity_clause((v, v + 1), 0))
            for v in range(1, size)
        ]
        ring.append(Stage((1, size), parity_clause((size, 1), int(unsat))))
        yield "equality-ring", unsat, ring

        chain = []
        for i in range(1, size + 1):
            variables = (i, i + 1, size + 1 + i)
            clauses = parity_clause(variables, 0)
            if unsat and i == size // 2:
                clauses += parity_clause(variables, 1)
            chain.append(Stage(variables, clauses))
        yield "xor-chain", unsat, chain


def checked_formula(stages):
    """Validate the path certificate before passing its identical CNF to each solver."""
    last = {}
    for index, stage in enumerate(stages):
        for v in stage.bag:
            if v in last and last[v] != index - 1:
                raise ValueError("disconnected variable occurrence")
            last[v] = index
        if any(abs(lit) not in stage.bag for c in stage.clauses for lit in c):
            raise ValueError("clause outside its bag")
    return tuple(c for stage in stages for c in stage.clauses)


def solve_path(stages, indexed):
    child_bag = ()
    child_rows = [()]
    counts = dict(rows=0, comparisons=0, inserts=0, lookups=0)
    for stage in reversed(stages):
        bag = stage.bag
        shared = tuple(v for v in child_bag if v in bag)
        parent_positions = tuple(bag.index(v) for v in shared)
        child_positions = tuple(child_bag.index(v) for v in shared)
        local = tuple(
            tuple((bag.index(abs(lit)), lit > 0) for lit in clause)
            for clause in stage.clauses
        )
        if indexed:
            index = {tuple(row[i] for i in child_positions) for row in child_rows}
            counts["inserts"] += len(child_rows)
        kept = []
        for row in product((False, True), repeat=len(bag)):
            counts["rows"] += 1
            if not all(any(row[i] == positive for i, positive in clause) for clause in local):
                continue
            key = tuple(row[i] for i in parent_positions)
            if indexed:
                counts["lookups"] += 1
                match = key in index
            else:
                match = False
                for child_row in child_rows:
                    counts["comparisons"] += 1
                    if key == tuple(child_row[i] for i in child_positions):
                        match = True
                        break
            if match:
                kept.append(row)
        child_bag, child_rows = bag, kept
    return bool(child_rows), counts


def measure(call):
    reference = call()
    times = []
    for _ in range(7):
        start = perf_counter_ns()
        actual = call()
        times.append(perf_counter_ns() - start)
        assert actual == reference
    answer, counts = reference
    return answer, dict(counts if isinstance(counts, dict) else vars(counts),
                        median_us=round(median(times) / 1000, 1))


def main():
    model = train("cost")
    result = []
    for size in (8, 24, 64):
        for family, unsat, stages in instances(size):
            formula = canonical(checked_formula(stages))
            scan, scan_counts = measure(lambda: solve_path(stages, False))
            index, index_counts = measure(lambda: solve_path(stages, True))
            neural, neural_counts = measure(lambda: solve(formula, model))
            assert scan == index == neural == (not unsat), (family, size, unsat)
            result.append(dict(family=family, size=size, sat=scan, clauses=len(formula),
                               bag_size=max(len(s.bag) for s in stages),
                               scan=scan_counts, index=index_counts, neural=neural_counts))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
