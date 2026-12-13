"""An ordered hit reversing a conditional sign must be reciprocal."""

from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import A, R, bad, replay, sampling


def problem():
    side = [2, -2, 0, 2, 0, 2, 0, -2, 0, -2, 0]
    returns = [(0, 1, 2, -1), (3, 1, 4, -1), (5, 1, 6, 1), (3, 7, 8, 1)]
    children = [(0, 1, -1), (1, 3, 1), (1, 5, -1), (3, 7, 1)]
    x, y = 15, 16
    witnesses = [(0, 2, -1, 1), (6, 1, -1, 1), (8, 7, -1, -1), (x, y, -1, -1)]
    f, e = sampling(side, returns, children, witnesses, extra=2)
    for i, j, d in ((0, 1, 1), (1, 0, 2), (y, 9, -1), (y, 10, 2)):
        f.append([e(i, j, d)])
    for i, j in ((x, 1), (y, 0), (9, 1), (10, 2)):
        for k, d in product(range(9), A):
            f.append([-e(j, k, d), e(i, k, d)])
    for a, b, c in bad:
        if a == 2:
            for k in range(11):
                f.append([-e(y, k, b), -e(x, k, c)])
                f.append([-e(9, k, b), -e(10, k, c)])
        if b == 2:
            for i in range(y + 1):
                f.append([-e(i, 10, a), -e(i, 9, c)])
    for i, j, d in product(range(y + 1), range(11), R):
        if side[j]:
            f.append([-e(i, 10, d), -e(i, j, d), e(j, 10, -side[j])])
    for i, j, d in children:
        f.append([-e(i, 10, d), e(j, 10, -side[j])])
    return f


if __name__ == "__main__":
    f = problem()
    indices, p = json.loads((HERE / "mismatch.json").read_text())
    if not replay([f[i] for i in indices], p):
        raise ValueError("invalid certificate")
    print(len(f), len(indices), len(p))
