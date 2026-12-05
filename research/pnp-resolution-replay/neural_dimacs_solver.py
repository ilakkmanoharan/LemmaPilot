"""Exact DIMACS SAT with adaptive neural ranking and residual memoization."""
from __future__ import annotations
import argparse
from dataclasses import dataclass
from pathlib import Path

from neural_exact_cache import CONFLICT, Counts, canonical, features, forward, propagate, restrict, train


class BinaryCache:
    """Trie over an unambiguous bit encoding of a canonical residual."""

    def __init__(self, width):
        self.width = width
        self.root = [None, None, None]

    def node(self, formula):
        node = self.root

        def follow(bit):
            nonlocal node
            if node[bit] is None:
                node[bit] = [None, None, None]
            node = node[bit]

        for clause in formula:
            follow(1)
            for literal in clause:
                follow(1)
                follow(int(literal > 0))
                for bit in range(self.width - 1, -1, -1):
                    follow((abs(literal) >> bit) & 1)
            follow(0)
        follow(0)
        return node


@dataclass
class Frame:
    memo: list
    second: tuple | None


def solve(formula, model, policy="neural"):
    counts = Counts()
    width = max((abs(lit).bit_length() for clause in formula for lit in clause), default=1)
    cache = BinaryCache(width)
    stack = []
    while True:
        key = propagate(formula, counts)
        counts.probes += 1
        counts.key_literals += sum(map(len, key))
        memo = cache.node(key)
        answer = memo[2]
        if answer is not None:
            counts.hits += 1
        else:
            counts.misses += 1
            if key == CONFLICT:
                answer = False
            elif not key:
                answer = True
            else:
                rows = features(key)
                if policy == "occurrence":
                    frequency = {}
                    for clause in key:
                        for lit in clause:
                            frequency[abs(lit)] = frequency.get(abs(lit), 0) + 1
                    variable = max(rows, key=lambda v: (frequency[v], -v))
                else:
                    variable = max(rows, key=lambda v: (forward(*model, rows[v])[1], -v))
                counts.splits += 1
                stack.append(Frame(memo, restrict(key, -variable)))
                formula = restrict(key, variable)
                continue
            memo[2] = answer
        while stack:
            frame = stack[-1]
            if answer or frame.second is None:
                frame.memo[2] = answer
                stack.pop()
            else:
                formula, frame.second = frame.second, None
                break
        else:
            return answer, counts


def parse_dimacs(text):
    header = None
    variable_count = None
    clauses = []
    current = []
    for line in text.splitlines():
        fields = line.split()
        if not fields or fields[0] == "c":
            continue
        if fields[0] == "p":
            if header is not None or len(fields) != 4 or fields[1] != "cnf":
                raise ValueError("expected one p cnf header")
            variable_count, header = map(int, fields[2:])
            if variable_count < 0 or header < 0:
                raise ValueError("negative DIMACS counts")
            continue
        if header is None:
            raise ValueError("missing DIMACS header")
        for token in fields:
            literal = int(token)
            if literal == 0:
                clauses.append(tuple(sorted(set(current))))
                current.clear()
            elif abs(literal) <= variable_count:
                current.append(literal)
            else:
                raise ValueError("literal exceeds declared variable count")
    if current or header != len(clauses):
        raise ValueError("incomplete DIMACS input or incorrect clause count")
    return canonical(c for c in clauses if not any(-lit in c for lit in c))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formula", type=Path)
    parser.add_argument("--policy", choices=("neural", "occurrence"), default="neural")
    args = parser.parse_args()
    try:
        formula = parse_dimacs(args.formula.read_text())
    except (OSError, ValueError) as error:
        parser.error(str(error))
    model = train("cost") if args.policy == "neural" else None
    result, metrics = solve(formula, model, args.policy)
    print("s SATISFIABLE" if result else "s UNSATISFIABLE")
    print(f"c {metrics}")
