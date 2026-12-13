"""An induced mixed six-cycle has one cyclic orientation on every red edge."""

from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import R, sampling


def problem(stage):
    ends = [2] * 3 + [-2] * 3
    ring = [(i, 3 + (i + d) % 3) for i in range(3) for d in (0, -1)]
    returns = []
    children = []
    witnesses = []
    for h, l in ring:
        w = len(ends)
        ends.append(0)
        returns.append((h, l, w, 0))
        for i, a, b in product((h, l), R, R):
            witnesses.append((i, w, a, b))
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
    for h, l, w, _ in returns[:6]:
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
    add(e(0, 3, 1))
    add(*(-v for v in directed))
    return f
