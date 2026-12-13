"""The ordered signs and marks at two missed companions."""

import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad
from threebad import replay


def problem(add):
    opts = [0, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15]
    witnesses = [0, 2, 5, 7, 8, 9, 11, 12, 14, 15, 16, 17, 26, 27, 29]
    ends = [2, -2, 0, -2, 0, 2, 2, 2, -2, -2, -2]
    returns = [(0, 1, 2), (0, 3, 4)]
    children = [(0, 3, -1), (0, 1, 1)]
    for k in opts:
        i = [1, 3, *range(5, 11)][k // 2]
        j = len(ends)
        children.append((i, j, R[k % 2]))
        ends += [-ends[i], 0]
        h, l = (i, j) if ends[i] == 2 else (j, i)
        returns.append((h, l, j + 1))
    extra = []
    for k in witnesses:
        h, l, w = returns[k // 8]
        extra.append(((h, l)[(k // 4) % 2], w, R[(k // 2) % 2], R[k % 2]))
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

    add(e(0, 1, -2))
    add(e(0, 3, -2))
    pairs = [(1, 0), (3, 0), (1, 2), (3, 4)]
    for a in [(-1, 1, -2, -2), (-1, 2, -2, -1), (2, 1, 1, -2)]:
        add(*[-e(i, j, t) for (i, j), t in zip(pairs, a)])
    for i in (5, 8):
        for j, k in combinations(range(i, i + 3), 2):
            add(e(j, k, 1), e(j, k, -1))
    for i, j, d in children:
        joint(i, j, d)
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        for i, d, j in product(rows, R, D):
            add(-e(i, w, d), -e(i, j, d), e(j, w, -ends[j]))
        for i, j, d in children:
            add(-e(i, w, d), e(j, w, -ends[j]))
        for a, b, c in permutations([h, l, w]):
            for i, j, d in product(V, V, R):
                add(-e(i, a, d), -e(i, c, -d), -e(j, b, -d), -e(j, c, d), e(i, j, d))
    for z, (x, y, r, s) in enumerate(extra, v):
        for k in V:
            for a, b, c in bad:
                if a == r:
                    add(-e(z, k, b), -e(x, k, c))
                if a == s:
                    add(-e(z, k, b), -e(y, k, c))

    return 4 * len(rows) * v


def verify(indices, hints):
    selected = set(indices)
    formula = []
    count = 0

    def add(*clause):
        nonlocal count
        if count in selected:
            formula.append(clause)
        count += 1

    bound = problem(add)
    if not all(c and all(type(x) is int and 0 < abs(x) <= bound for x in c) for c in hints):
        raise ValueError("Invalid clause")
    if not replay(formula, hints):
        raise ValueError("Invalid conflict proof")
    print(count, len(formula), len(hints))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with gzip.open(HERE / "missed.json.gz", "rt") as handle:
        verify(*json.load(handle))
