"""Any two separators of the same pair have blue ordered comparisons."""

from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad, checked


def problem(add):
    ends = [2, -2, 0, 0]
    returns = [(0, 1, 2), (0, 1, 3)]
    children = [(0, 1, 1), (1, 0, -1)]
    choices = [
        (2, 1, 2),
        (3, 1, 2),
        (2, -1, 2),
        (3, -1, 2),
        (2, 1, -2),
        (2, -1, -2),
        (0, -1, -2),
        (1, 1, 2),
        (4, 1, -2),
        (4, -1, -2),
        (6, -1, -2),
        (8, 1, -2),
        (10, 1, -2),
        (12, -1, 2),
        (14, 1, 2),
    ]
    for i, d, b in choices:
        j = len(ends)
        ends.extend([b, 0])
        children.append((i, j, d))
        h, l = (i, j) if b == -2 else (j, i)
        returns.append((h, l, j + 1))
    witnesses = [14, 15, 22, 36, 44, 50, 53, 55, 69, 82, 106, 107, 113,
                 124, 125, 126, 128, 130, 131]
    early = len(ends)
    late = []
    for i, j, d in children:
        if i in (2, 3):
            late.append((i, j, d, len(ends)))
            ends.extend([ends[j], 0])
    n = len(ends)
    cols = range(n)
    x, y = n, n + 1
    rows = range(n + 2 + len(witnesses))
    # A middle between a bounded probe and an extreme may reach that end.
    risk = {w: ends[h] or ends[l] for h, l, w in returns if not ends[h] or not ends[l]}

    def far(w):
        return 4 * n * len(rows) + w + 1

    def e(i, j, d):
        return 1 + 4 * (len(ends) * i + j) + A.index(d)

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

    for w, b in risk.items():
        for i in rows:
            add(-far(w), -e(i, w, -b))

    def guard(w, b):
        return [far(w)] if risk.get(w) == b else []

    def marks(w):
        for i, j, d in product(rows, cols, R):
            b = ends[j] or risk.get(j)
            if b:
                target = [-far(j)] if j in risk else []
                add(-e(i, w, d), -e(i, j, d), e(j, w, -b), *target, *guard(w, b))
        for i, j, d in children:
            add(-e(i, w, d), e(j, w, -ends[j]), *guard(w, ends[j]))

    add(e(0, 1, 1))
    add(e(1, 0, -1))
    for w in (2, 3):
        add(e(0, w, 2))
        add(e(1, w, -2))
    add(e(2, 3, 1))

    for i, j, d in children:
        joint(i, j, d)
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        marks(w)

    # Take x from W, y from V and retain their actual targets and middles.
    def inherit(i, p):
        for j, d in product(range(early), A):
            add(-e(p, j, d), e(i, j, d))

    inherit(x, 2)
    inherit(y, 3)
    last(x, y, 1)
    for i, j, d, k in late:
        p = x if i == 2 else y
        inherit(k, j)
        inherit(k + 1, j + 1)
        add(e(p, k, d))
        add(e(p, k + 1, -ends[k]))
        joint(k + 1, k, -ends[k])
        marks(k + 1)

    for z, code in enumerate(witnesses, y + 1):
        h, l, w = returns[code // 8]
        last((h, l)[code // 4 % 2], z, R[code // 2 % 2])
        last(w, z, R[code % 2])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    indices, hints = json.loads((HERE / "repeated.json").read_text())
    keep = set(indices)
    f = []
    count = 0

    def add(*c):
        global count
        if count in keep:
            f.append(list(c))
        count += 1

    problem(add)
    if not checked(f, hints):
        raise ValueError("Invalid conflict proof")
    print(count, len(f), len(hints))
