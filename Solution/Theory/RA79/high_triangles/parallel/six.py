"""At most six separated reciprocal pairs under parallel sign hypotheses."""

import gzip
import json
import sys
from itertools import product, permutations, combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import A, R, bad, replay


def problem():
    n = 7
    V = range(3 * n)
    W = range(2 * n, 3 * n)
    B = range(2 * n)
    F = []

    def add(*c):
        F.append(list(c))

    def e(i, j, d):
        return 1 + 4 * (len(V) * i + j) + A.index(d)

    def side(j):
        return 2 if j % 2 == 0 else -2

    def active(i, j):
        if i == j:
            return False
        if i in W:
            return j in W
        if j in W:
            return True
        return i % 2 == j % 2

    for i, j in product(V, repeat=2):
        if not active(i, j):
            continue
        row = [e(i, j, r) for r in A]
        add(*row)
        for a, b in combinations(row, 2):
            add(-a, -b)
        if j in B:
            add(-e(i, j, -side(j)))
    for i, j, k in permutations(V, 3):
        if not (active(i, j) and active(j, k) and active(i, k)):
            continue
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))
    for i in range(n):
        h, l, w = 2 * i, 2 * i + 1, 2 * n + i
        add(e(h, w, 2))
        add(e(l, w, -2))
        for j in range(n):
            if i == j:
                continue
            p, q = 2 * j, 2 * j + 1
            add(e(p, w, -2), e(q, w, 2))
            add(-e(p, w, -2), -e(p, h, 2))
            add(-e(q, w, 2), -e(q, l, -2))
            add(-e(p, w, 2))
            add(-e(q, w, -2))

    def record(i, u, x, y):
        h, l, w = 2 * i, 2 * i + 1, 2 * n
        return ([e(h, w, -2), e(h, 0, x)] if u & 1 else [e(h, w, x)]) + (
            [e(l, w, 2), e(l, 1, y)] if u & 2 else [e(l, w, y)]
        )

    for i, j in combinations(range(1, n), 2):
        for a, b in product(product((1, 2, 3), R, R), repeat=2):
            if b <= a:
                add(*[-q for q in record(i, *a) + record(j, *b)])
    return F


if __name__ == "__main__":
    with gzip.open(HERE / "six.json.gz", "rt") as handle:
        hints = json.load(handle)
    f = problem()
    if not replay(f, hints):
        raise ValueError("invalid certificate")
    print(len(f), len(hints))
