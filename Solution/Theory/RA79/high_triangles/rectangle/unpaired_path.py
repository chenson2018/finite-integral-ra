"""No crossing joins two unpaired probes."""

from itertools import product
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import A, R, bad, replay, sampling
from octahedron import legal


def problem(s):
    side = [2, -2, -2, 2, 2, -2] + [0] * 5
    returns = [(0, 1, 6, 1), (0, 2, 7, -1), (3, 2, 8, 1), (4, 1, 9, -1), (4, 5, 10, -s)]
    children = []
    choices = (
        [(0, -1), (3, -1), (4, -1), (5, 1)] if s == -1 else [(4, 1), (4, -1), (5, -1)]
    )
    for i, d in choices:
        j = len(side)
        side.extend([-side[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if side[i] == 2 else (j, i, j + 1, -d))
    witnesses = allw(s)
    w = [v for v in witnesses if v[:2] != (0, 3)]
    b = [v for v in witnesses if v[:2] == (0, 3)]
    f, e = sampling(side, returns, children, w, extra=len(b))
    n = len(side)
    for z, (i, j, u, v) in enumerate(b, n + len(w)):
        guard = [e(i, j, d) for d in A if not legal(d, v, u)]
        for p, r in [(i, u), (j, v)]:
            for a, y, c in bad:
                if a == r:
                    for k in range(n):
                        f.append(guard + [-e(p, k, c), -e(z, k, y)])
    for i, j, d in [
        (0, 1, 1),
        (1, 0, 2),
        (2, 0, 1),
        (0, 2, -2),
        (3, 2, 1),
        (2, 3, -1),
        (3, 8, 2),
        (2, 8, -2),
        (1, 4, 1),
        (4, 1, -2),
        (4, 10, 2),
        (5, 10, -2),
        (5, 4, s),
    ]:
        f.append([e(i, j, d)])
    for i in (0, 1):
        for j in range(n):
            if side[j] != -side[i]:
                continue
            f.append([e(i, j, side[j]), e(j, i, side[i])])
            f.append([-e(i, j, -1)])
            f.append([-e(j, i, -1)])
            for k in range(n):
                f.append([-e(i, k, side[i]), -e(j, k, side[j])])
    if s == -1:
        f.append([e(0, 11, -2)])
    return f


def allw(s):
    parents = [0, 3, 4, 5] if s == -1 else [4, 4, 5]
    pairs = [
        (0, 6),
        (6, 1),
        (0, 7),
        (7, 2),
        (3, 8),
        (8, 2),
        (4, 9),
        (9, 1),
        (4, 10),
        (10, 5),
    ]
    for i, p in enumerate(parents):
        j = 11 + i * 2
        pairs += [(p, j + 1), (j + 1, j)]
    if s == -1:
        pairs.append((0, 3))
    return [(i, j, a, b) for i, j in pairs for a, b in product(R, repeat=2)]


if __name__ == "__main__":
    cert = json.loads((HERE / "unpaired_path.json").read_text())
    for s in R:
        f = problem(s)
        indices, proof = cert[str(s)]
        if not replay([f[i] for i in indices], proof):
            raise ValueError("Invalid proof")
        print(s, len(f), len(indices), len(proof))
