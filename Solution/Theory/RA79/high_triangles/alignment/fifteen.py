"""Check the bound on a sequence of pairs with independent high probes."""

import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path

from aligned import A, R, bad
from threebad import replay


def problem(add, rectangle):
    ends = [2, -2] * 4 + [0] * 4
    returns = [(2 * i, 2 * i + 1, 8 + i) for i in range(4)]
    misses = [(2 * i, 2 * j + 1) for i, j in permutations(range(4), 2)]

    children = []
    for i in range(8):
        j = len(ends)
        children.append((i, j))
        ends += [-ends[i], 0]
        h, l = (i, j) if ends[i] == 2 else (j, i)
        returns.append((h, l, j + 1))

    extra = [(x, w, d, d) for h, l, w in returns for x in (h, l) for d in R]
    extra += [(i, j, a, b) for i, j in misses if not rectangle or i > j
              for a, b in product(R, repeat=2)]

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

    def joint(i, j, d, *guard):
        for a, b, c in bad:
            if a == d:
                for k in V:
                    add(*guard, -e(j, k, b), -e(i, k, c))
            if b == d:
                for k in rows:
                    add(*guard, -e(k, i, a), -e(k, j, c))

    add(e(0, 1, 1))
    for h in range(0, 8, 2):
        add(-e(h, h + 1, -2))
        add(-e(h + 1, h, 2))
    for i, j in misses:
        add(e(i, j - 1, 2))
        if rectangle:
            if i > j:
                joint(i, j, -2)
        elif i > j:
            add(e(i, j, -2))
        else:
            add(e(j, i, 2))

    if rectangle:
        for k in range(4):
            add(e(2 * k, 8 + k, 2))
            add(e(2 * k + 1, 8 + k, -2))

    def choice(i, d):
        if rectangle:
            return e(i, i ^ 1, -d)
        h = i - i % 2
        return e(h, h + 1, d if i % 2 else -d)

    for (i, j), d in product(children, R):
        joint(i, j, d, -choice(i, d))
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        for i, d, j in product(rows, R, D):
            add(-e(i, w, d), -e(i, j, d), e(j, w, -ends[j]))
        for (i, j), d in product(children, R):
            add(-choice(i, d), -e(i, w, d), e(j, w, -ends[j]))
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


def verify(rectangle, indices, lemmas):
    selected = set(indices)
    formula = []
    count = 0

    def add(*clause):
        nonlocal count
        if count in selected:
            formula.append(clause)
        count += 1

    problem(add, rectangle)
    if not all(c and all(type(x) is int and 0 < abs(x) <= 4 * 124 * 28 for x in c) for c in lemmas):
        raise ValueError("Invalid clause")
    if not replay(formula, lemmas):
        raise ValueError("Invalid conflict proof")
    print("rectangle" if rectangle else "hits", count, len(formula), len(lemmas))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for name in ("fifteen", "rectangles"):
        path = Path(__file__).with_name(name + ".json.gz")
        with gzip.open(path, "rt") as handle:
            verify(name == "rectangles", *json.load(handle))
