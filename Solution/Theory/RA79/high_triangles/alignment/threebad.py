"""Check that no four reciprocal pairs with only internal mixed hits
can all have a red endpoint mark at a return."""

import gzip
import json
import sys
from itertools import combinations, permutations, product
from pathlib import Path

from aligned import A, R, bad

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import replay as python_replay


def replay(clauses, hints):
    """By default use MiniSat only to check unit conflicts."""
    if "--stdlib" in sys.argv:
        return python_replay(clauses, hints)
    from pysat.solvers import Solver
    with Solver(name="minisat22", bootstrap_with=clauses) as solver:
        for c in hints:
            status, _ = solver.propagate(assumptions=[-x for x in c])
            if status:
                return False
            solver.add_clause(c)
        return not solver.propagate()[0]


def problem(negative, add):
    signs = [1] * (4 - negative) + [-1] * negative
    ends = [2, -2] * 4 + [0] * 4
    returns = [(2 * i, 2 * i + 1, 8 + i) for i in range(4)]
    misses = [(2 * i, 2 * j + 1) for i, j in permutations(range(4), 2)]

    children = []
    for i in range(8):
        j = len(ends)
        d = -signs[i // 2] if i % 2 == 0 else signs[i // 2]
        children.append((i, j, d))
        ends += [-ends[i], 0]
        h, l = (i, j) if ends[i] == 2 else (j, i)
        returns.append((h, l, j + 1))

    extra = [(x, w, d, d) for h, l, w in returns for x in (h, l) for d in R]
    extra += [(i, j, a, b) for i, j in misses for a, b in product(R, repeat=2)]

    v = len(ends)
    V = range(v)
    D = [i for i in V if ends[i]]
    rows = range(v + len(extra))

    def e(i, j, d):
        return 1 + 4 * (i * v + j) + A.index(d)

    for i, j in product(rows, V):
        a = [e(i, j, d) for d in A]
        add(*a)
        for b, c in combinations(a, 2):
            add(-b, -c)
        if ends[j]:
            add(-e(i, j, -ends[j]))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
    for i, j, k in product(rows, V, V):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))

    def joint(i, j, d):
        for a, b, c in bad:
            if a == d:
                for k in V:
                    add(-e(j, k, b), -e(i, k, c))
            if b == d:
                for k in rows:
                    add(-e(k, i, a), -e(k, j, c))

    for k, d in enumerate(signs):
        h = 2 * k
        add(e(h, h + 1, d))
        add(e(h + 1, h, -d))
    for i, j in misses:
        add(e(i, j, -2))
        add(e(j, i, 2))

    for i, j, d in children:
        joint(i, j, d)
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        for i, d, j in product(rows, R, D):
            add(-e(i, w, d), -e(i, j, d), e(j, w, -ends[j]))
        for i, j, d in children:
            add(-e(i, w, d), e(j, w, -ends[j]))
    for h, l, w in returns:
        for a, b, c in permutations([h, l, w]):
            for i, j, d in product(rows, V, R):
                add(-e(i, a, d), -e(i, c, -d), -e(j, b, -d), -e(j, c, d), e(i, j, d))
    # An ordinary z sends r to a generic sample of x and s to one of y.
    for z, (x, y, r, s) in enumerate(extra, v):
        for k in V:
            for a, b, c in bad:
                if a == r:
                    add(-e(x, k, b), -e(z, k, c))
                if a == s:
                    add(-e(y, k, b), -e(z, k, c))

    for i, d in enumerate(signs):
        add(e(2 * i, 8 + i, -d), e(2 * i + 1, 8 + i, d))


def verify(test, indices, lemmas):
    selected = set(indices)
    formula = []
    count = 0

    def add(*clause):
        nonlocal count
        if count in selected:
            formula.append(clause)
        count += 1

    problem(test, add)
    if not all(c and all(type(x) is int and 0 < abs(x) <= 4 * 124 * 28 for x in c) for c in lemmas):
        raise ValueError("Invalid clause")
    if not replay(formula, lemmas):
        raise ValueError("Invalid conflict proof")
    print(test, count, len(formula), len(lemmas))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        proofs = json.load(handle)
    for negative in range(3):
        verify(negative, *proofs[negative])
