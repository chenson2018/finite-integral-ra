"""A mixed chordless six-cycle would colour all ordinary points with three colours."""

import gzip
import json
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import R, bad, replay, sampling


def problem(stage, add):
    side = [2] * 3 + [-2] * 3 + [0] * 6
    ring = [(i, 3 + (i + d) % 3) for i in range(3) for d in (0, -1)]
    returns = [(h, l, w, 0) for w, (h, l) in enumerate(ring, 6)]
    witnesses = [
        (i, w, a, b) for h, l, w, _ in returns for i, a, b in product((h, l), R, R)
    ]

    # Fixed point choices. The coordinate p means x (0) or y (1).
    if stage == 0:
        options = [(0, b, d) for b, d in product((2, -2), R)]
    elif stage == 1:
        options = [(0, 2, -1), (0, -2, 1)]
    else:
        options = [(0, 2, -1), (0, -2, 1), (0, -2, -1),
                   (1, 2, 1), (1, -2, 1), (1, -2, -1)]
    fixed = []
    for p, b, d in options:
        fixed.append((p, len(side), d))
        side.extend([b, 0])

    children = []
    if stage >= 2:
        for _, i, _ in fixed:
            for d in R:
                j = len(side)
                children.append((i, j, d))
                side.extend([-side[i], 0])
                returns.append((i, j, j + 1, d) if side[i] == 2 else (j, i, j + 1, -d))

    class Sink:
        def append(self, clause):
            add(*clause)

    size = 1 + int(stage >= 2)
    _, e = sampling(side, returns, children, witnesses, extra=size, sink=Sink())
    cols = range(len(side))
    x = len(side) + len(witnesses)
    y = x + 1
    rows = range(x + size)

    for i, j in product(cols, repeat=2):
        if side[i] == 2 and side[j] == -2:
            add(-e(i, j, -2), e(j, i, 2))
            add(-e(j, i, 2), e(i, j, -2))
    for i, j, d in children:
        add(-e(i, j, side[j]))
    for k, (h, l) in enumerate(ring):
        add(e(h, l, R[k % 2]))
        add(e(l, h, -R[k % 2]))
        add(e(h, 6 + k, 2))
        add(e(l, 6 + k, -2))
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
        for i, k, r in children:
            add(-e(i, w, r), e(k, w, -side[k]))

    if stage == 0:
        for i in range(6):
            add(e(x, i, side[i]))
    elif stage == 1:
        add(e(x, 0, 1))
        add(e(x, 4, -1))
    else:
        add(e(x, 0, 1))
        add(e(y, 2, -1))
        last(x, y, R[stage - 2])


def verify(stage, proof):
    indices, hints = proof
    keep = set(indices)
    clauses = []
    count = 0

    def add(*c):
        nonlocal count
        if count in keep:
            clauses.append(c)
        count += 1

    problem(stage, add)
    if not replay(clauses, hints):
        raise ValueError("Invalid conflict proof")
    print(stage, count, len(clauses), len(hints))


if __name__ == "__main__":
    with gzip.open(HERE / "nohex.json.gz", "rt") as f:
        zero, one, two, three = json.load(f)
    for stage, proof in enumerate((zero, one, two, three)):
        verify(stage, proof)
