"""Every probe has one sign whose conditional companions are all hit."""

from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad, checked


def problem():
    # H N+ W+ N- W- K+ T+ K- T- U+ V+ U- V- A B
    ends = [2, -2, 0, -2, 0, 2, 0, 2, 0, -2, 0, -2, 0, 2, 0]
    children = [(0, 1, 1), (0, 3, -1), (1, 5, 1), (3, 7, -1)]
    returns = [(0, 1, 2), (0, 3, 4), (5, 1, 6), (7, 3, 8)]
    cols = range(15)
    x, y = 15, 16
    rows = range(21)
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

    # The two misses and one reverse hit.
    add(e(0, 1, -2))
    add(e(0, 3, -2))
    add(e(1, 0, 1), e(1, 0, -1))
    for i, j, d in children:
        joint(i, j, d)
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        marks(w)
        for i, j, d in children:
            add(-e(i, w, d), e(j, w, -ends[j]))

    def inherit(i, p, n):
        for j, d in product(range(n), A):
            add(-e(p, j, d), e(i, j, d))

    # First sample x. Keep the actual targets and middle probes at x.
    inherit(x, 0, 9)
    for u, n, d in [(9, 1, 1), (11, 3, -1)]:
        inherit(u, n, 9)
        inherit(u + 1, n + 1, 9)
        add(e(x, u, d))
        add(e(x, u + 1, 2))
        joint(u + 1, u, 2)

    # Sample y after the first thirteen columns are fixed.
    inherit(y, 1, 13)
    inherit(13, 5, 13)
    inherit(14, 6, 13)
    last(x, y, -2)
    add(e(y, 13, 1))
    add(e(y, 14, -2))
    joint(13, 14, 2)
    marks(14)

    for i, j, k, a, b in [(x, y, 17, 1, 1), (x, y, 18, 1, -1),
                          (1, 2, 19, 1, -1), (1, 6, 20, 1, -1)]:
        last(i, k, a)
        last(j, k, b)
    return f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    indices, hints = json.loads((HERE / "hit.json").read_text())
    f = problem()
    if not checked([f[i] for i in indices], hints):
        raise ValueError("Invalid conflict proof")
    print(len(f), len(indices), len(hints))
