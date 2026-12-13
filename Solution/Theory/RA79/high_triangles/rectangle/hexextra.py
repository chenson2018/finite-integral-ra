"""A component missing an induced six-cycle is forced, unique and complete."""

import gzip
import json
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import R, bad, replay, sampling


def problem(stage):
    side = [2] * 3 + [-2] * 3 + [0] * 6
    ring = [(i, 3 + (i + d) % 3) for i in range(3) for d in (0, -1)]
    returns = [(h, l, w, 0) for w, (h, l) in enumerate(ring, 6)]
    children = []
    fixed = []
    if stage < 4:
        for p, b in [(0, -2), (1, 2)]:
            for d in R:
                fixed.append((p, len(side), d))
                side.extend([b, 0])
    else:
        side.extend([2, -2])
        if stage != 5:
            side.append(0)
            returns.append((12, 13, 14, 0))
        if stage == 6:
            side.extend([2, -2, 0])
            returns.append((15, 16, 17, 0))
        if stage >= 7:
            side.extend([2, 0])
            returns.append((15, stage - 4, 16, 0))
    witnessed = returns if stage < 7 else returns[:6]
    witnesses = [
        (i, w, a, b) for h, l, w, _ in witnessed for i, a, b in product((h, l), R, R)
    ]
    sources = {4: [12], 5: [12, 13], 6: []}
    if stage >= 4:
        for i in sources.get(stage, [15]):
            for d in R:
                j = len(side)
                children.append((i, j, d))
                side.extend([-side[i], 0])
                returns.append((i, j, j + 1, d) if side[i] == 2 else (j, i, j + 1, -d))

    extra = 2 if stage < 4 else 0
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
    for i, j, d in children:
        add(-e(i, j, side[j]))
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

    def pattern(i, p, q):
        add(e(p, i, 1))
        add(e(p, (i + 2) % 3, -1))
        add(e(q, 3 + i, -1))
        add(e(q, 3 + (i + 1) % 3, 1))
        for j in range(3):
            add(e(p, 3 + j, -2))
            add(e(q, j, 2))

    if stage < 4:
        add(e(x, 0, 1))
        add(e(y, 3, -1) if stage < 2 else e(y, 4, 1))
        for j in range(3):
            add(e(x, 3 + j, -2))
            add(e(y, j, 2))
        last(x, y, R[stage % 2])
    elif stage == 4:
        add(e(12, 0, 1))
        for j in range(3):
            add(e(12, 3 + j, -2))
        add(-e(12, 1, 2), -e(12, 2, -1),
            *(-e(13, j, d) for j, d in enumerate((2, 2, 2, -1, 1, -2))),
            e(1, 12, 2), e(5, 13, -2))
        # No red edge between rows carrying same-colour hits at one end.
        forbidden = [(j, (j + 2) % 3) for j in range(3)]
        forbidden += [(3 + (j + 1) % 3, 3 + j) for j in range(3)]
        for i, j in forbidden:
            for u, v, r in product(rows, cols, R):
                add(-e(u, i, 1), -e(v, j, -1), -e(u, v, r))
                add(-e(v, i, 1), -e(u, j, -1), -e(u, v, r))
            for u, v, _ in children:
                add(-e(u, i, 1), -e(v, j, -1))
                add(-e(v, i, 1), -e(u, j, -1))
            for z, (u, v, a, b) in enumerate(witnesses, len(side)):
                for t in (u, v):
                    add(-e(t, i, 1), -e(z, j, -1))
                    add(-e(z, i, 1), -e(t, j, -1))
    elif stage == 5:
        pattern(0, 12, 13)
        add(e(12, 13, -2))
    elif stage == 6:
        for i, p, q in [(0, 12, 13), (1, 15, 16)]:
            pattern(i, p, q)
            add(-e((i + 1) % 3, p, 2))
            add(-e(3 + (i + 2) % 3, q, -2))
        add(e(12, 16, -2))
        add(e(15, 13, -2))
    else:
        pattern(0, 12, 13)
        add(-e(1, 12, 2))
        add(-e(5, 13, -2))
        add(e(15, 13, -2))
        for j in range(3, 6):
            if j != stage - 4:
                add(e(15, j, -2))
        for i, j, d in children:
            add(*(-e(h, j, -2) for h in range(3)))
    return f


if __name__ == "__main__":
    with gzip.open(HERE / "hexextra.json.gz", "rt") as handle:
        cases = json.load(handle)
    if len(cases) != 10:
        raise ValueError("Unexpected proof count")
    for stage, (indices, hints) in enumerate(cases):
        f = problem(stage)
        if not replay([f[i] for i in indices], hints):
            raise ValueError("Invalid conflict proof")
        print(stage, len(f), len(indices), len(hints))
