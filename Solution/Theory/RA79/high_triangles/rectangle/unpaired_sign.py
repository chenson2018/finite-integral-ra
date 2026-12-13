"""An unpaired probe sends ordered crossings in just one sign."""

from itertools import product
from pathlib import Path
import sys
import json

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import A, R, bad, replay, sampling

steps = [(0, 1), (0, -1), (1, 1), (1, -1), (3, 1), (3, -1), (5, 1), (7, 1), (9, -1)]


def problem():
    witnesses = [
        (0, 2, -1, 1),
        (0, 4, 1, -1),
        (0, 4, -1, -1),
        (4, 3, 1, -1),
        (4, 3, -1, 1),
        (5, 6, -1, 1),
        (5, 6, -1, -1),
        (6, 1, -1, -1),
        (7, 8, 1, -1),
        (8, 1, -1, 1),
        (9, 10, 1, -1),
        (10, 3, 1, 1),
        (10, 3, 1, -1),
    ]
    side = [2]
    children, returns = [], []
    for i, d in steps:
        j = len(side)
        b = side[i]
        side.extend([-b, 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if b == 2 else (j, i, j + 1, -d))
    # Three actual high targets at the two low samples.
    side.extend([2, 0, 2, 0, 2, 0])
    n = len(side)
    x = n + len(witnesses)
    y = x + 1
    z = x + 2
    f, e = sampling(side, returns, children, witnesses, extra=3)
    for i, j, d in [
        (0, 1, 1),
        (0, 3, -1),
        (y, 19, -1),
        (z, 21, 1),
        (z, 23, -1),
        (y, 20, -2),
        (z, 22, -2),
        (z, 24, -2),
    ]:
        f.append([e(i, j, d)])
    for i, j, lim in [
        (x, 0, 19),
        (y, 1, 19),
        (19, 7, 19),
        (20, 8, 19),
        (z, 3, 21),
        (21, 9, 21),
        (22, 10, 21),
        (23, 11, 21),
        (24, 12, 21),
    ]:
        for k, d in product(range(lim), A):
            f.append([-e(j, k, d), e(i, k, d)])
    for i, b in enumerate(side):
        if b == -2:
            f.append([e(0, i, -2), e(i, 0, 2)])
    for v, r in [(y, 1), (z, -1)]:
        for a, b, c in bad:
            if a == r:
                for i in range(n):
                    f.append([-e(v, i, b), -e(x, i, c)])
    for j in (19, 21, 23):
        for a, b, c in bad:
            if a == 2:
                for i in range(n):
                    f.append([-e(j + 1, i, b), -e(j, i, c)])
            if b == 2:
                for i in range(z + 1):
                    f.append([-e(i, j, a), -e(i, j + 1, c)])
    return f


if __name__ == "__main__":
    clauses = problem()
    indices, p = json.loads((HERE / "unpaired_sign.json").read_text())
    if not replay([clauses[i] for i in indices], p):
        raise ValueError("Invalid proof")
    print(len(clauses), len(indices), len(p))
