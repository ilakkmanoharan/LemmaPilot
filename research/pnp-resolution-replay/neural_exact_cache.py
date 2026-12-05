"""Reproducible neural splitting experiment on the Lean selector family.

One regressor learns measured low-probe splits. A selector-first control
uses the same features, search, unit propagation, and memoization.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
import argparse
import math
import random


CONFLICT = ((),)


def canonical(clauses):
    return tuple(sorted(set(clauses)))


def instance(size, seed):
    labels = list(range(1, 4 * size + 3))
    random.Random(seed).shuffle(labels)
    clauses = []
    role = {}
    for index in range(size):
        x, shared, left, right = labels[4 * index : 4 * index + 4]
        clauses.extend((tuple(sorted((x, shared, left))), tuple(sorted((-x, shared, right)))))
        role[x] = "selector"
        for v in (shared, left, right):
            role[v] = "marker"
    a, b = labels[-2:]
    for sa in (-1, 1):
        for sb in (-1, 1):
            clauses.append(tuple(sorted((sa * a, sb * b))))
    role[a] = role[b] = "conflict"
    return canonical(clauses), role


def features(formula):
    occurrences = defaultdict(Counter)
    for clause in formula:
        for lit in clause:
            occurrences[abs(lit)][(len(clause), lit > 0)] += 1
    categories = ((2, False), (2, True), (3, False), (3, True))
    return {v: (1.0, *(counts[c] / 2 for c in categories)) for v, counts in occurrences.items()}


def forward(hidden_weights, output_weights, row):
    hidden = [math.tanh(sum(w * x for w, x in zip(weights, row))) for weights in hidden_weights]
    return hidden, output_weights[0] + sum(w * h for w, h in zip(output_weights[1:], hidden))


def train(priority):
    rng = random.Random(3817)
    hidden_weights = [[rng.uniform(-0.3, 0.3) for _ in range(5)] for _ in range(6)]
    output_weights = [rng.uniform(-0.3, 0.3) for _ in range(7)]
    examples = []
    for size in (2, 3, 5):
        formula, roles = instance(size, 300 + size)
        rows = features(formula)
        if priority == "selector":
            targets = {"selector": 1.0, "conflict": 0.5, "marker": 0.0}
            examples.extend((row, targets[roles[v]]) for v, row in rows.items())
        else:
            baseline = {v: sum(row[1:]) for v, row in rows.items()}
            top = max(baseline.values()) + 1
            measured = {v: solve(formula, baseline | {v: top})[1].probes for v in rows}
            best, worst = min(measured.values()), max(measured.values())
            assert best < worst
            examples.extend((row, (worst - measured[v]) / (worst - best)) for v, row in rows.items())
    for _ in range(65):
        rng.shuffle(examples)
        for row, target in examples:
            hidden, prediction = forward(hidden_weights, output_weights, row)
            delta = 0.04 * (prediction - target)
            for index, (weights, activation) in enumerate(zip(hidden_weights, hidden), start=1):
                gradient = delta * output_weights[index] * (1 - activation ** 2)
                for column, value in enumerate(row):
                    weights[column] -= gradient * value
                output_weights[index] -= delta * activation
            output_weights[0] -= delta
    return hidden_weights, output_weights


@dataclass
class Counts:
    probes: int = 0
    key_literals: int = 0
    hits: int = 0
    misses: int = 0
    units: int = 0
    splits: int = 0


def restrict(formula, lit):
    return canonical(
        (tuple(x for x in clause if x != -lit) if -lit in clause else clause)
        for clause in formula if lit not in clause
    )


def propagate(formula, counts):
    while formula:
        if not formula[0]:
            return CONFLICT
        unit = next((c[0] for c in formula if len(c) == 1), None)
        if unit is None:
            break
        formula = restrict(formula, unit)
        counts.units += 1
    return formula


def solve(formula, scores):
    counts = Counts()
    memo = {}

    def visit(residual):
        key = propagate(residual, counts)
        counts.probes += 1
        counts.key_literals += sum(map(len, key))
        if key in memo:
            counts.hits += 1
            return memo[key]
        counts.misses += 1
        if key == CONFLICT:
            answer = False
        elif not key:
            answer = True
        else:
            candidates = {abs(lit) for clause in key for lit in clause}
            split = max(candidates, key=lambda v: (scores[v], -v))
            counts.splits += 1
            answer = visit(restrict(key, split)) or visit(restrict(key, -split))
        memo[key] = answer
        return answer

    return visit(formula), counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sizes", type=int, nargs="+", default=[4, 8, 12])
    sizes = parser.parse_args().sizes
    if any(size < 1 for size in sizes):
        parser.error("sizes must be positive")
    print("policy,n,probes,misses,hits,units,splits,key_literals")
    for policy in ("selector", "cost"):
        model = train(policy)
        for size in sizes:
            formula, roles = instance(size, 1000 + size)
            scores = {v: forward(*model, row)[1] for v, row in features(formula).items()}
            by_role = {role: [score for v, score in scores.items() if roles[v] == role]
                       for role in ("selector", "conflict", "marker")}
            if policy == "selector":
                assert min(by_role["selector"]) > max(by_role["conflict"])
                assert min(by_role["conflict"]) > max(by_role["marker"])
            else:
                assert min(by_role["conflict"]) > max(by_role["selector"] + by_role["marker"])
            satisfiable, metrics = solve(formula, scores)
            assert not satisfiable
            assert metrics.misses == (2 ** (size + 1) if policy == "selector" else 2)
            print(policy, size, metrics.probes, metrics.misses, metrics.hits,
                  metrics.units, metrics.splits, metrics.key_literals, sep=",")


if __name__ == "__main__":
    main()
