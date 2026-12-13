"""Check the mark restrictions for two reciprocal pairs."""

import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path

from aligned import A, R, bad, checked


def problem(test, add):
    ends = [2, -2, 2, -2, 0, 0]
    returns = [(0, 1, 4), (2, 3, 5)]
    extra = [(0, 4, 1, 1), (1, 4, -1, -1)]
    if test == "equal":
        signs = (1, 1)
        misses = [(1, 2), (1, 3), (2, 0), (3, 1)]
        options = (1, 2, 5, 6)
        extra += [(0, 4, -1, -1), (0, 3, 1, 1), (0, 3, -1, 1), (1, 2, 1, -1)]
    else:
        signs = (1, -1)
        misses = [(0, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)]
        options = (1, 2, 4, 7)
    children = []
    for u in options:
        i = u // 2
        j = len(ends)
        children.append((i, j, R[u % 2]))
        ends += [-ends[i], 0]
        h, l = (i, j) if ends[i] == 2 else (j, i)
        returns.append((h, l, j + 1))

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
        add(e(i, j, ends[j]))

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

    add(e(0, 4, -1))
    if test == "opposite":
        add(e(1, 4, 1))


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
    if not all(c and all(type(x) is int and x for x in c) for c in lemmas):
        raise ValueError("Invalid clause")
    if not checked(formula, lemmas):
        raise ValueError("Invalid conflict proof")
    print(test, count, len(formula), len(lemmas))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        proofs = json.load(handle)
    for name in ("equal", "opposite"):
        verify(name, *proofs[name])
