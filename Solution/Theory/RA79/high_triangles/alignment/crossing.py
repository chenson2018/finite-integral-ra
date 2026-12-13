"""A mixed directed path forces mixed reciprocity. See crossing.md."""

import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path

from aligned import A, R, bad, checked


def problem(mode, options, add):
    ends = [2, -2, 2]
    # Ordered mixed comparisons. Both give joint contacts for free.
    edges = [(0, 1, 1), (1, 2, -1 if mode == "opposite" else 1)]
    if mode in ("plus", "minus"):
        ends += [2, -2]
        edges.append((3, 4, 1 if mode == "plus" else -1))
    if mode == "triangle":
        ends += [2, 2, 2]
    n = len(ends)
    returns = []
    children = {}
    for i, j, _ in edges:
        h, l = (i, j) if ends[i] == 2 else (j, i)
        returns.append((h, l, len(ends)))
        ends.append(0)
    for u in options:
        i = u // 2 if u < 2 * n else children[u // 2 - n][1]
        j = len(ends)
        children[u] = (i, j, R[u % 2])
        ends += [-ends[i], 0]
        h, l = (i, j) if ends[i] == 2 else (j, i)
        returns.append((h, l, j + 1))

    v = len(ends)
    V = range(v)
    D = [i for i in V if ends[i]]
    first = returns[:len(edges) + 2 * n]
    extra = [(x, w, d) for h, l, w in first for x in (h, l) for d in R]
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

    for i, j, d in edges:
        add(e(i, j, d))
    for i, j, d in children.values():
        joint(i, j, d)
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        for i, d, j in product(rows, R, D):
            add(-e(i, w, d), -e(i, j, d), e(j, w, -ends[j]))
        for i, j, d in children.values():
            add(-e(i, w, d), e(j, w, -ends[j]))
    for h, l, w in first:
        for a, b, c in permutations([h, l, w]):
            for i, j, d in product(rows, V, R):
                add(-e(i, a, d), -e(i, c, -d), -e(j, b, -d), -e(j, c, d), e(i, j, d))
    for z, (x, w, d) in enumerate(extra, v):
        for k in V:
            for a, b, c in bad:
                if a == d:
                    add(-e(z, k, b), -e(x, k, c))
                    add(-e(z, k, b), -e(w, k, c))

    # No reciprocal ordered hits between the two ends.
    for i, j in product(D, repeat=2):
        if ends[i] == 2 and ends[j] == -2:
            add(e(i, j, -2), e(j, i, 2))
    if mode == "opposite":
        return
    for i, j, k in permutations(D, 3):
        if ends[i] == ends[k] != ends[j]:
            for d in R:
                add(-e(i, j, d), -e(j, k, -d))
    if mode == "plus":
        add(-e(3, 1, 1))
    elif mode == "minus":
        add(-e(0, 4, 1))
    elif mode == "triangle":
        for i, j in product(D, repeat=2):
            if ends[i] == 2 and ends[j] == -2:
                add(-e(i, j, 1), e(i, 1, 1))
                add(-e(i, j, -1), e(0, j, 1))
        for i, j in combinations([3, 4, 5], 2):
            add(-e(i, j, 2))
    else:
        raise ValueError(mode)


cases = {
    "opposite": [*range(6), 8, 9, 15, 17],
    "plus": [*range(10), 18],
    "minus": [*range(10), 18, 19],
    "triangle": list(range(12)),
}


def verify(mode, data):
    indices, lemmas = data
    selected = set(indices)
    formula = []
    count = 0

    def add(*clause):
        nonlocal count
        if count in selected:
            formula.append(clause)
        count += 1

    problem(mode, cases[mode], add)
    if not all(c and all(type(x) is int and x for x in c) for c in lemmas):
        raise ValueError("Invalid clause")
    if not checked(formula, lemmas):
        raise ValueError(f"Invalid conflict proof for {mode}")
    print(mode, count, len(formula), len(lemmas))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        data = json.load(handle)
    for mode in cases:
        verify(mode, data[mode])
