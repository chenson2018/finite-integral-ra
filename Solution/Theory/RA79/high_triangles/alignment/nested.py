"""Signed supports for three reciprocal pairs with no other ordered hits."""

import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path

from aligned import A, R, bad, checked


def problem(test, add):
    ends = [2, -2] * 3 + [0] * 3
    returns = [(0, 1, 6), (2, 3, 7), (4, 5, 8)]
    if test == "signs":
        signs = (-1, 1, 1)
        options = (0, 5, 10)
        extra = [(5, 8, 1)]
    else:
        signs = (1, 1, 1)
        options = (1, 2, 5, 6, 9, 10)
        extra = [(2, 7, -1), (3, 7, 1)]
    if test == "edge":
        extra += [(0, 6, -1), (1, 6, 1)]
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
    rows = range(v + len(extra) + (2 if test != "signs" else 0))

    def e(i, j, d):
        return 7 + 4 * (i * v + j) + A.index(d)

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
    for i, j in product(range(6), repeat=2):
        if i // 2 != j // 2:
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
    for z, (x, w, d) in enumerate(extra, v):
        for k in V:
            for a, b, c in bad:
                if a == d:
                    add(-e(z, k, b), -e(x, k, c))
                    add(-e(z, k, b), -e(w, k, c))

    if test == "nesting":
        add(e(0, 6, 2))
        x = v + len(extra)
        y = x + 1
        add(1, 2, 3)
        add(4, 5, 6)
        for k in range(3):
            h = 2 * k
            add(-(1 + k), e(x, h + 1, -1))
            add(-(1 + k), e(x, h, 2))
            add(-(4 + k), e(y, h, 1))
            add(-(4 + k), e(y, h + 1, -2))

    if test == "edge":
        add(*[e(k, 6 + k // 2, ends[k]) for k in range(6)])
        x = v + len(extra)
        y = x + 1
        add(e(x, 3, 1))
        add(e(x, 5, -2))
        add(e(y, 5, 1))
        for k in V:
            for a, b, c in bad:
                if a == 1:
                    add(-e(y, k, b), -e(x, k, c))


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
    for name in ("signs", "nesting", "edge"):
        verify(name, *proofs[name])
