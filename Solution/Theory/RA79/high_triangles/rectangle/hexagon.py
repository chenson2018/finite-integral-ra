"""An induced mixed six-cycle has one cyclic orientation on every red edge."""

import gzip
import json
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import R, bad, replay, sampling


def problem(stage):
    ends = [2] * 3 + [-2] * 3
    ring = [(i, 3 + (i + d) % 3) for i in range(3) for d in (0, -1)]
    if stage == 2:
        # A fourth high probe meets all three lows.
        ends.append(2)
    returns = []
    children = []
    witnesses = []
    selected = [range(6), (1, 3, 4), ()][stage]
    if stage == 2:
        ends.append(0)
        returns.append((6, 5, 7, 0))
    for index in selected:
        h, l = ring[index]
        w = len(ends)
        ends.append(0)
        returns.append((h, l, w, 0))
        for i, a, b in product((h, l), R, R):
            witnesses.append((i, w, a, b))
    if not stage:
        for k in range(1, 12):
            i, d = k // 2, R[k % 2]
            j = len(ends)
            ends.extend([-ends[i], 0])
            children.append((i, j, d))
            if ends[i] == 2:
                returns.append((i, j, j + 1, d))
            else:
                returns.append((j, i, j + 1, -d))
    f, e = sampling(ends, returns, children, witnesses)

    def add(*c):
        f.append(list(c))

    for i, j in product(range(len(ends)), repeat=2):
        if ends[i] == 2 and ends[j] == -2:
            add(-e(i, j, -2), e(j, i, 2))
            add(-e(j, i, 2), e(i, j, -2))
    for i, j, d in children:
        add(-e(i, j, ends[j]))
    for h, l, w, _ in returns[:len(selected)]:
        add(e(h, w, 2))
        add(e(l, w, -2))
    for i in range(3):
        add(e(i, 3 + (i + 1) % 3, -2))
    for i, j in ring:
        add(-e(i, j, -2))

    directed = []
    for k, (i, j) in enumerate(ring):
        d = R[k % 2]
        directed.extend([e(i, j, d), e(j, i, -d)])
    if stage == 2:
        for v in directed:
            add(v)
        for j in range(3, 6):
            add(-e(6, j, -2))
        add(e(6, 7, 2))
        add(e(5, 7, -2))
    elif stage == 0:
        add(e(0, 3, 1))
        add(*(-v for v in directed))
    else:
        for v in directed:
            add(v)
        # A negative joint comparison on the first edge.
        for a, b, c in bad:
            if a == -1:
                for j in range(len(ends)):
                    add(-e(3, j, b), -e(0, j, c))
            if b == -1:
                for i in range(len(ends) + len(witnesses)):
                    add(-e(i, 0, a), -e(i, 3, c))
    return f


if __name__ == "__main__":
    with gzip.open(HERE / "hexagon.json.gz", "rt") as handle:
        first, second, third = json.load(handle)
    for stage, (indices, hints) in enumerate([first, second, third]):
        f = problem(stage)
        if not replay([f[i] for i in indices], hints):
            raise ValueError("Invalid conflict proof")
        print(stage, len(f), len(indices), len(hints))
