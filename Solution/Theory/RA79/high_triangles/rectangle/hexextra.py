"""A component missing an induced six-cycle is forced, unique and complete."""

from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import R, bad, sampling


def problem(stage):
    side = [2] * 3 + [-2] * 3 + [0] * 6
    ring = [(i, 3 + (i + d) % 3) for i in range(3) for d in (0, -1)]
    returns = [(h, l, w, 0) for w, (h, l) in enumerate(ring, 6)]
    children = []
    fixed = []
    for p, b in [(0, -2), (1, 2)]:
        for d in R:
            fixed.append((p, len(side), d))
            side.extend([b, 0])
    witnesses = [
        (i, w, a, b) for h, l, w, _ in returns for i, a, b in product((h, l), R, R)
    ]
    extra = 2
    f, e = sampling(side, returns, children, witnesses, extra=extra)
    cols = range(len(side))
    x = len(side) + len(witnesses)
    y = x + 1
    rows = range(x + extra)

    def add(*c):
        f.append(list(c))

    for i, j in product(cols, repeat=2):
        if side[i] == 2 and side[j] == -2:
            add(-e(i, j, -2), e(j, i, 2))
            add(-e(j, i, 2), e(i, j, -2))
    for k, (h, l) in enumerate(ring):
        add(e(h, l, R[k % 2]))
        add(e(l, h, -R[k % 2]))
    for h, l, w, d in returns:
        if not d:
            add(e(h, w, 2))
            add(e(l, w, -2))
            add(-e(h, l, -2))
    for i in range(3):
        add(e(i, 3 + (i + 1) % 3, -2))

    def last(i, j, d):
        for a, b, c in bad:
            if a == d:
                for k in cols:
                    add(-e(j, k, b), -e(i, k, c))

    for p, j, d in fixed:
        w = j + 1
        add(e(x + p, j, d))
        add(e(x + p, w, -side[j]))
        last(w, j, -side[j])
        for a, b, c in bad:
            if b == -side[j]:
                for i in rows:
                    add(-e(i, w, a), -e(i, j, c))
        for i, k, r in product(rows, cols, R):
            if side[k]:
                add(-e(i, w, r), -e(i, k, r), e(k, w, -side[k]))
        add(*(-e(j, k, side[k]) for k in range(6) if side[k] == -side[j]))

    add(e(x, 0, 1))
    add(e(y, 3, -1) if stage < 2 else e(y, 4, 1))
    for j in range(3):
        add(e(x, 3 + j, -2))
        add(e(y, j, 2))
    last(x, y, R[stage % 2])
    return f
