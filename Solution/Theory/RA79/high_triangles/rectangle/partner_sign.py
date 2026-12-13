"""Comparisons with a partner of the low target of an unpaired high source."""

from itertools import product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import R, A, bad, sampling, replay
from octahedron import legal

params = {
    0: ([(1, 1), (3, -1)], [3], [(0, -1)]),
    1: ([(1, -1), (3, -1), (7, 1)], [3], [(0, -1)]),
    2: ([(1, -1), (3, 1)], [1, 3], [(0, -1), (1, -1)]),
}
witnesses = [
    [[0, 2, -1, 1], [0, 4, 1, -1], [4, 3, 1, -1], [-1, 3, -1, 1]],
    [[2, 1, 1, -1], [0, 4, 1, -1], [-1, 3, -1, 1], [-1, 3, -2, -1]],
    [[0, 2, 1, 1], [0, 2, -1, 1], [4, 3, -1, -1], [-1, 3, -1, 1]],
]


def problem(case):
    wits = witnesses[case]
    steps, samples, keep = params[case]
    side = [2, -2, 0, -2, 0, 2, 0]
    returns = [(0, 1, 2, 1), (0, 3, 4, -1), (5, 1, 6, 1 if case == 0 else -1)]
    children = [(0, 1, 1), (0, 3, -1)]
    facts = [(0, 1, 1), (0, 3, -2), (5, 6, 2), (1, 6, -2)]
    facts.extend(
        [
            [(5, 1, 1), (1, 5, -1)],
            [(5, 1, -1), (1, 5, 1), (5, 0, 2)],
            [(5, 1, -1), (1, 5, 1), (0, 5, -1)],
        ][case]
    )
    for i, d in steps:
        j = len(side)
        side.extend([-side[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if side[i] == 2 else (j, i, j + 1, -d))
    n = len(side) + 2 * len(keep)
    joint = [w for w in wits if w[0] >= 0]
    guards = [w for w in wits if w[0] < 0]
    x = n + len(wits)
    inherit = []
    late = []
    arr = {}
    for h, i in enumerate([0] + samples, x):
        arr[i] = h
        size = len(side)
        inherit.append((h, i, size))
        for p, j, d in children:
            if p != i or (i, d) not in keep:
                continue
            k = len(side)
            side.extend([side[j], 0])
            inherit.extend([(k, j, size), (k + 1, j + 1, size)])
            facts.extend([(h, k, d), (h, k + 1, side[i])])
            late.append((k + 1, k, side[i]))
    assert len(side) == n
    f, e = sampling(
        side, returns, children, joint, extra=len(guards) + len(samples) + 1
    )
    for i, j, d in facts:
        f.append([e(i, j, d)])
    for i, j, size in inherit:
        for k, r in product(range(size), A):
            f.append([-e(j, k, r), e(i, k, r)])
    for j, b in enumerate(side):
        if b == -2:
            f.append([e(0, j, -2), e(j, 0, 2)])
            f.append([-e(0, j, -1)])
            f.append([-e(j, 0, -1)])
    for i, j, d in late:
        for a, b, c in bad:
            if a == d:
                for k in range(n):
                    f.append([-e(j, k, b), -e(i, k, c)])
            if b == d:
                for k in range(x + len(samples) + 1):
                    f.append([-e(k, i, a), -e(k, j, c)])
    for i in samples:
        for a, b, c in bad:
            for k in range(n):
                f.append([-e(0, i, a), -e(arr[i], k, b), -e(x, k, c)])
    for z, (_, i, u, v) in enumerate(guards, n + len(joint)):
        guard = [e(0, i, d) for d in A if not legal(d, v, u)]
        for row, r in [(x, u), (arr[i], v)]:
            for a, b, c in bad:
                if a == r:
                    for k in range(n):
                        f.append(guard + [-e(row, k, c), -e(z, k, b)])
    return f


if __name__ == "__main__":
    cert = json.loads((HERE / "partner_sign.json").read_text())
    for k in range(3):
        f = problem(k)
        indices, p = cert[str(k)]
        if not replay([f[i] for i in indices], p):
            raise ValueError("Invalid certificate")
        print(k, len(f), len(indices), len(p))
