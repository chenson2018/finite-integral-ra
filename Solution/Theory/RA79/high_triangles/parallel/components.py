"""Check the exclusion of one-way crossings between reciprocal components."""

from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "alignment"))
from aligned import A, R, bad, checked


def problem(orientation):
    H = [0, 2]
    L = [1, 3]
    returns = [(0, 1, 4, 1)]
    if orientation == -1:
        returns.append((2, 3, 5, -1))
    children = []
    for i, d in [(1, -1), (3, -1)] if orientation == 1 else [(0, -1), (1, -1), (3, 1)]:
        j = 4 + len(returns) + len(children)
        children.append((i, j, d))
        if i in H:
            L.append(j)
            returns.append((i, j, j + 1, d))
        else:
            H.append(j)
            returns.append((j, i, j + 1, -d))
    V = range(4 + len(returns) + len(children))
    f = []

    def add(*a):
        f.append(list(a))

    def e(i, j, d):
        return 1 + 4 * (len(V) * i + j) + A.index(d)

    for i, j in product(V, V):
        row = [e(i, j, a) for a in A]
        add(*row)
        for a, b in combinations(row, 2):
            add(-a, -b)
        if j in H:
            add(-e(i, j, -2))
        if j in L:
            add(-e(i, j, 2))
        if i == j:
            for d in R:
                add(-e(i, i, d))
    for i, j, k in product(V, V, V):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))
    for h, l, w, d in returns:
        for i, j, r in [(h, l, d), (h, w, 2), (w, l, 2)]:
            for k in V:
                for a, b, c in bad:
                    if a == r:
                        add(-e(j, k, b), -e(i, k, c))
                    if b == r:
                        add(-e(k, i, a), -e(k, j, c))
        for i, d in product(V, R):
            for k in H:
                add(-e(i, w, d), -e(i, k, d), e(k, w, -2))
            for k in L:
                add(-e(i, w, d), -e(i, k, d), e(k, w, 2))
        for i, j, r in children:
            add(-e(i, w, r), e(j, w, -2 if j in H else 2))

    for i, j, d in [
        (0, 1, 1),
        (1, 0, 1),
        (2, 3, orientation),
        (3, 2, orientation),
        (2, 1, -1),
        (1, 2, 2),
    ]:
        add(e(i, j, d))
    for i, j, d in product(H, L, R):
        add(-e(i, j, d), -e(j, i, -d))
    return f


hints = {
    1: [[-128]],
    -1: [
        [-10, 147],
        [-178, 395],
        [-394, 182, 16, 147, 178, -421],
        [182, 147, 16, -421, 395],
        [147],
        [-14, 43],
        [16, 43],
        [24, 23],
        [-48],
    ],
}

if __name__ == "__main__":
    for d in R:
        f = problem(d)
        if not checked(f, hints[d]):
            raise ValueError("invalid proof")
        print(d, len(f), len(hints[d]))
