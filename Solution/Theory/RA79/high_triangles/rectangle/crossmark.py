"""Opposite mismatches force separation."""

from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad, checked


def problem():
    ends = [2]
    children = []
    returns = []
    for i, d in [(0, 1), (0, -1), (1, 1), (1, -1),
                 (3, -1), (5, -1), (7, 1), (7, -1)]:
        j = len(ends)
        ends.extend([-ends[i], 0])
        children.append((i, j, d))
        h, l = (i, j) if ends[i] == 2 else (j, i)
        returns.append((h, l, j + 1))
    cols = range(17)
    rows = range(21)
    f = []

    def add(*c):
        f.append(list(c))

    def e(i, j, d):
        return 1 + 4 * (17 * i + j) + A.index(d)

    for i, j in product(rows, cols):
        labels = [e(i, j, d) for d in A]
        add(*labels)
        for a, b in combinations(labels, 2):
            add(-a, -b)
        if ends[j]:
            add(-e(i, j, -ends[j]))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
    for i, j, k in product(rows, cols, cols):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))

    def last(i, j, d):
        for a, b, c in bad:
            if a == d:
                for k in cols:
                    add(-e(j, k, b), -e(i, k, c))

    def joint(i, j, d):
        last(i, j, d)
        for a, b, c in bad:
            if b == d:
                for k in rows:
                    add(-e(k, i, a), -e(k, j, c))

    def marks(w):
        for i, j, d in product(rows, cols, R):
            if ends[j]:
                add(-e(i, w, d), -e(i, j, d), e(j, w, -ends[j]))

    add(e(0, 1, -1))
    add(e(0, 3, 1))
    add(-e(1, 2, -2))

    # The hit theorem at three parents.
    for i, j, k in [(0, 1, 3), (1, 5, 7), (7, 13, 15)]:
        add(-e(i, j, ends[j]), -e(i, k, ends[k]))

    for i, j, d in children:
        joint(i, j, d)
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        marks(w)
        for i, j, d in children:
            add(-e(i, w, d), e(j, w, -ends[j]))

    for i, j, k, a, b in [(0, 2, 17, 1, -1), (0, 2, 18, -1, -1),
                          (1, 2, 19, -1, -1), (1, 8, 20, 1, -1)]:
        last(i, k, a)
        last(j, k, b)
    return f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    indices, hints = json.loads((HERE / "crossmark.json").read_text())
    f = problem()
    if not checked([f[i] for i in indices], hints):
        raise ValueError("Invalid conflict proof")
    print(len(f), len(indices), len(hints))
