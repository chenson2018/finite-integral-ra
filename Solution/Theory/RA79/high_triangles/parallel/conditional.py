"""Conditional high companions when a mixed comparison has only one red order."""

from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "alignment"))
from aligned import A, R, bad, checked


def problem():
    H = [0, 2, 3]
    L = [1, 7, 9]
    V = range(11)
    y = 11
    rows = range(12)
    returns = [(0, 1, 4, 1), (2, 1, 5, -1), (3, 1, 6, 1), (3, 7, 8, 1), (3, 9, 10, -1)]
    children = [(1, 3, -1), (3, 7, 1), (3, 9, -1)]
    f = []

    def add(*a):
        f.append(list(a))

    def e(i, j, d):
        return 1 + 4 * (len(V) * i + j) + A.index(d)

    for i, j in product(rows, V):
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
    for i, j, k in product(rows, V, V):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))
    for h, l, w, d in returns:
        for i, j, r in [(h, l, d), (h, w, 2), (w, l, 2)]:
            for k in rows:
                for a, b, c in bad:
                    if k in V and a == r:
                        add(-e(j, k, b), -e(i, k, c))
                    if b == r:
                        add(-e(k, i, a), -e(k, j, c))
        for i, d in product(rows, R):
            for k in H:
                add(-e(i, w, d), -e(i, k, d), e(k, w, -2))
            for k in L:
                add(-e(i, w, d), -e(i, k, d), e(k, w, 2))
        for i, j, r in children:
            add(-e(i, w, r), e(j, w, -2 if j in H else 2))
    for k in V:
        for a, b, c in bad:
            if a == 1:
                add(-e(y, k, b), -e(4, k, c))
                add(-e(y, k, b), -e(1, k, c))
    for i, j, d in [(0, 1, 1), (1, 0, 1), (0, 2, -1), (2, 1, -1), (1, 2, 2)]:
        add(e(i, j, d))
    add(-e(3, 1, 1))
    return f


hints = [[-138], [-57], [87, -154, -24], [-329, 316, -65], [316, 330, 331, -65], [156]]
if __name__ == "__main__":
    f = problem()
    if not checked(f, hints):
        raise ValueError("invalid proof")
    print(len(f), len(hints))
