"""Exact residual SAT search with a charged sequential scheduler."""
from collections import Counter
import csv
from itertools import product
import random
import sys


def pigeonhole(holes):
    clauses = []
    fresh = (holes + 1) * holes + 1
    rows = [[1 + i * holes + j for j in range(holes)] for i in range(holes + 1)]
    for row in rows:
        while len(row) > 3:
            clauses.append((row[0], row[1], fresh))
            row = [-fresh, *row[2:]]
            fresh += 1
        clauses.append(tuple(row))
    clauses.extend((-rows[i][j], -rows[k][j])
                   for j in range(holes) for i in range(holes + 1) for k in range(i + 1, holes + 1))
    return tuple(clauses)


def random_k_sat(n, clauses, seed):
    rng = random.Random(seed)
    return tuple(tuple(v * rng.choice((-1, 1)) for v in rng.sample(range(1, n + 1), 3))
                 for _ in range(clauses))


class Search:
    def __init__(self, adaptive, memo, bits):
        self.adaptive = adaptive
        self.memo = memo
        self.ledger = Counter()
        self.cache = []
        self.trie = {}
        self.bits = bits

    def assign(self, f, literal):
        out = []
        for clause in f:
            self.ledger["literal_scans"] += 2 * len(clause) + 1
            if literal not in clause:
                out.append(tuple(x for x in clause if x != -literal))
        return tuple(out)

    def trie_key(self, f):
        # 00 ends the formula, 01 ends a clause, and 1 starts a literal.
        key = []
        for clause in f:
            for lit in clause:
                key.extend((1, int(lit > 0)))
                key.extend((abs(lit) >> i) & 1 for i in range(self.bits))
            key.extend((0, 1))
        key.extend((0, 0))
        self.ledger["key_cells"] += len(key)
        return key

    def probe(self, f):
        self.ledger["probes"] += 1
        if self.memo == "trie":
            key = self.trie_key(f)
            node = self.trie
            for bit in key:
                self.ledger["cache_compare_cells"] += 1
                if bit not in node:
                    return key, None
                node = node[bit]
            return key, node.get("answer")
        self.ledger["key_cells"] += sum(len(clause) + 1 for clause in f)
        for key, answer in self.cache:
            self.ledger["cache_compare_cells"] += 1 + 8 * (len(key) + len(f))
            if key == f:
                return f, answer
        return f, None

    def record(self, key, answer):
        if self.memo == "trie":
            node = self.trie
            for bit in key:
                self.ledger["cache_compare_cells"] += 1
                if bit not in node:
                    node[bit] = {}
                    self.ledger["cache_compare_cells"] += 1
                node = node[bit]
            node["answer"] = answer
        else:
            self.cache.append((key, answer))
        self.ledger["inserts"] += 1

    def solve(self, f):
        self.ledger["requests"] += 1
        self.ledger["schedule"] += 2  # entering and retiring one serialized request
        while True:
            unit = None
            for clause in f:
                self.ledger["unit_tests"] += 1
                if not clause:
                    return False
                if unit is None and len(clause) == 1:
                    unit = clause[0]
            if unit is None:
                break
            f = self.assign(f, unit)
        if not f:
            return True
        if self.memo:
            cache_key, found = self.probe(f)
            if found is not None:
                self.ledger["hits"] += 1
                return found
        counts = Counter()
        for clause in f:
            for lit in clause:
                counts[abs(lit)] += 1
                self.ledger["rank_cells"] += 1
        v = max(counts, key=lambda k: (counts[k], -k)) if self.adaptive else min(counts)
        self.ledger["rank_cells"] += len(counts)
        self.ledger["expansions"] += 1
        self.ledger["schedule"] += 3  # charge two child submissions and a join
        answer = self.solve(self.assign(f, v)) or self.solve(self.assign(f, -v))
        if self.memo:
            self.record(cache_key, answer)
        return answer


def main():
    instances = {f"php-{h + 1}-{h}": pigeonhole(h) for h in (3, 4, 5)}
    instances.update({f"random-22-{seed}": random_k_sat(22, 95, seed) for seed in (24, 25, 26)})
    observed = ["requests", "expansions", "probes", "hits", "inserts"]
    charged = ["schedule", "literal_scans", "unit_tests", "key_cells", "cache_compare_cells",
               "rank_cells", "inserts"]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["instance", "clauses", "policy", "sat", *observed, *charged[:-1], "charged_work"])
    for name, f in instances.items():
        results = set()
        bits = max(abs(lit) for clause in f for lit in clause).bit_length()
        for adaptive, memo in product((False, True), ("", "scan", "trie")):
            search = Search(adaptive, memo, bits)
            result = search.solve(f)
            results.add(result)
            counts = search.ledger
            writer.writerow([name, len(f), f"{'occurrence' if adaptive else 'fixed'}{'-' + memo if memo else ''}",
                             result, *[counts[k] for k in observed + charged[:-1]],
                             sum(counts[k] for k in charged)])
        assert len(results) == 1
        if name.startswith("php-"):
            assert results == {False}


if __name__ == "__main__":
    main()
