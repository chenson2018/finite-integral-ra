"""Missing one conditional companion forces the opposite sign."""

from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad, checked


def problem():
    # H N+ W+ N- W- K+ T+ K- T- J S U+ V+ U- V-
    ends = [2, -2, 0, -2, 0, 2, 0, 2, 0, 2, 0, -2, 0, -2, 0]
    children = [(0, 1, 1), (0, 3, -1), (1, 5, 1), (1, 7, -1), (3, 9, -1)]
    returns = [(0, 1, 2), (0, 3, 4), (5, 1, 6), (7, 1, 8), (9, 3, 10)]
    cols = range(15)
    x = 15
    rows = range(20)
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

    # Miss at N+, wrong sign at N-, and the hit theorem at N+.
    add(e(0, 1, -2))
    add(e(0, 3, 1))
    add(-e(1, 5, 2), -e(1, 7, 2))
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
    inherit(x, 0, 11)
    for u, n, d in [(11, 1, 1), (13, 3, -1)]:
        inherit(u, n, 11)
        inherit(u + 1, n + 1, 11)
        add(e(x, u, d))
        add(e(x, u + 1, 2))
        joint(u + 1, u, 2)

    for i, j, k, a, b in [(x, 3, 16, -1, 1), (1, 2, 17, 1, -1),
                          (3, 10, 18, 1, 1), (3, 10, 19, 1, -1)]:
        last(i, k, a)
        last(j, k, b)
    return f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    indices, hints = json.loads((HERE / "sign.json").read_text())
    f = problem()
    if not checked([f[i] for i in indices], hints):
        raise ValueError("Invalid conflict proof")
    print(len(f), len(indices), len(hints))
