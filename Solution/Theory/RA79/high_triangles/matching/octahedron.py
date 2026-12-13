"""A joint octahedron on two triples must have consistent cyclic signs."""

import gzip
import json
import sys
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad, legal


def problem(indices):
    # The first ten Boolean variables are signs on edges, positive for +1.
    E = [(i, j + 3) for i, j in product(range(3), repeat=2) if i != j]
    edges = [(0, 2)] + E + [(3, 4), (4, 5), (5, 3)]
    ends = [2] * 3 + [-2] * 3 + [0] * 6
    T = [(h, l, w) for w, (h, l) in enumerate(E, 6)]
    C = []
    for i, d in product(range(6), R):
        k = len(ends)
        ends.extend([-ends[i], 0])
        T.append((i, k, k + 1) if i < 3 else (k, i, k + 1))
        C.append((i, k, d))
    n = len(ends)
    V = range(n)
    U = range(12)
    # We regenerate every clause and retain only the requested subset.
    selected = set(indices)
    count = 0
    clauses = {}

    def add(*c):
        nonlocal count
        if count in selected:
            clauses[count] = c
        count += 1

    def e(i, j, d):
        return 11 + 4 * (i * n + j) + A.index(d)

    # Separate common neighbours on joint blue sides, then ordered witnesses.
    extra = []
    extra.extend([(w, i, a, a, True) for h, l, w in T[:6] for i in (h, l) for a in R])
    extra.extend(
        [
            (i, j, a, b, False)
            for i, j in permutations(U, 2)
            if i >= 6 or j >= 6
            for a, b in product(R, repeat=2)
        ]
    )
    rows = range(n + len(extra))

    def cols(i):
        return V if i < n else U

    for i in rows:
        D = cols(i)
        for j in D:
            r = [e(i, j, d) for d in A]
            add(*r)
            for a, b in combinations(r, 2):
                add(-a, -b)
            if i == j:
                add(e(i, j, 2), e(i, j, -2))
            if ends[j]:
                add(-e(i, j, -ends[j]))
            for k in D:
                for a, b, c in bad:
                    add(-e(i, j, a), -e(j, k, b), -e(i, k, c))

    # Sample any third probe before or after a fixed joint pair.
    def contact(i, j, d, *g):
        for a, b, c in bad:
            if a == d:
                for k in V:
                    add(*g, -e(j, k, b), -e(i, k, c))
            if b == d:
                for k in rows if i < 12 and j < 12 else V:
                    add(*g, -e(k, i, a), -e(k, j, c))

    contact(0, 1, 1)
    contact(1, 2, 1)
    for k, (i, j) in enumerate(edges, 1):
        for a in R:
            contact(i, j, a, -a * k)
    for i in range(3):
        add(e(i, i + 3, -2))
        add(e(i + 3, i, 2))
    for i, j, d in C:
        contact(i, j, d)
    for h, l, w in T:
        contact(h, w, 2)
        contact(w, l, 2)
        for i in rows if w < 12 else V:
            for j in cols(i):
                if ends[j]:
                    for a in R:
                        add(-e(i, w, a), -e(i, j, a), e(j, w, -ends[j]))
        for i, j, d in C:
            add(-e(i, w, d), e(j, w, -ends[j]))
        # The overlap rule for each mixed return (CrossOverlap.lean).
        for a, b, c in permutations([h, l, w]):
            for i in rows if w < 12 else V:
                for j in cols(i):
                    for d in R:
                        add(
                            -e(i, a, d),
                            -e(i, c, -d),
                            -e(j, b, -d),
                            -e(j, c, d),
                            e(i, j, d),
                        )
    for z, (i, j, a, b, must) in enumerate(extra, n):
        guard = [] if must else [e(i, j, d) for d in A if not legal(d, b, a)]
        for k in U:
            for r, s, c in bad:
                if a == r:
                    add(*guard, -e(z, k, s), -e(i, k, c))
                if b == r:
                    add(*guard, -e(z, k, s), -e(j, k, c))
    # Deny the cyclic assignment on all ten free signs.
    add(1, -2, 3, 4, -5, -6, 7, -8, -9, -10)
    return count, [clauses[i] for i in indices]


def replay(clauses, hints):
    """Check each new clause by unit propagation under its negation."""
    watches = {}
    units = []

    def insert(clause):
        if len(clause) == 1:
            units.append(clause[0])
        else:
            for x in clause[:2]:
                watches.setdefault(-x, []).append(clause)

    def conflict(clause):
        true = set()
        todo = units + [-x for x in clause]
        while todo:
            x = todo.pop()
            if x in true:
                continue
            if -x in true:
                return True
            true.add(x)
            waiting = watches.get(x, [])
            pos = 0
            while pos < len(waiting):
                row = waiting[pos]
                if row[0] == -x:
                    row[0], row[1] = row[1], row[0]
                if row[0] not in true:
                    for k in range(2, len(row)):
                        if -row[k] not in true:
                            row[1], row[k] = row[k], row[1]
                            watches.setdefault(-row[1], []).append(row)
                            waiting[pos] = waiting[-1]
                            waiting.pop()
                            break
                    else:
                        todo.append(row[0])
                        pos += 1
                    continue
                pos += 1
        return False

    for c in clauses:
        insert(list(c))
    for c in hints:
        if not c or not all(type(x) is int and x for x in c) or not conflict(c):
            return False
        insert(c)
    return conflict([])


if __name__ == "__main__":
    with gzip.open(HERE / "octahedron.json.gz", "rt") as handle:
        indices, hints = json.load(handle)
    count, clauses = problem(indices)
    if not replay(clauses, hints):
        raise ValueError("invalid certificate")
    print(count, len(clauses), len(hints))
