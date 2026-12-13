"""A parallel negative companion forces separation for ordered positive targets."""

from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad, checked


def problem():
    ends = [2, -2, 0, -2]
    children = []
    returns = [(0, 1, 2)]
    for i, d in [(1, 1), (1, -1), (3, -1), (6, 1), (8, 1)]:
        j = len(ends)
        ends.extend([-ends[i], 0])
        children.append((i, j, d))
        h, l = (i, j) if ends[i] == 2 else (j, i)
        returns.append((h, l, j + 1))

    ends.append(-2)
    cols = range(15)
    x = 15
    rows = range(18)
    f = []

    def add(*c):
        f.append(list(c))

    def e(i, j, d):
        return 1 + 4 * (15 * i + j) + A.index(d)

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

    add(e(0, 1, 1))
    add(e(0, 3, 1))
    add(e(3, 0, 1))
    add(-e(1, 2, -2), -e(0, 2, 2))

    for i, j, d in children:
        joint(i, j, d)
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        marks(w)
        for i, j, d in children:
            add(-e(i, w, d), e(j, w, -ends[j]))

    # Sample x,w on the coupled H,W side, retaining x's negative target.
    for i, p in [(x, 0), (14, 3)]:
        for j, d in product(range(14), A):
            add(-e(p, j, d), e(i, j, d))
    add(e(x, 14, -1))

    # Only the earlier columns have prescribed labels from w.
    last(x, 16, -1)
    for a, b, c in bad:
        if a == -1:
            for k in range(14):
                add(-e(16, k, b), -e(2, k, c))

    last(x, 17, -1)
    last(3, 17, 1)
    return f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    indices, hints = json.loads((HERE / "parallel_target.json").read_text())
    f = problem()
    if not checked([f[i] for i in indices], hints):
        raise ValueError("Invalid conflict proof")
    print(len(f), len(indices), len(hints))
