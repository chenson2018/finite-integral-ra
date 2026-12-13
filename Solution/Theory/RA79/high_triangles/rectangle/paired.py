"""No end probe lacks a reciprocal partner."""

from itertools import product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import A, R, bad, replay, sampling

WITNESSES = [
    (1, 4, 1, -1),
    (0, 6, 1, 1),
    (0, 6, 1, -1),
    (5, 6, 1, 1),
    (5, 6, -1, 1),
    (9, 10, -1, -1),
    (5, 10, -1, -1),
    (-1, 11, -1, 1),
    (1, 11, -1, 1),
    (-2, 15, -1, 1),
    (-2, 15, -1, -1),
    (14, 15, 1, 1),
]


def problem():
    # H L P W T N V J D K E B U C Q G
    side = [2, -2, 2, 0, 0, -2, 0, 2, 0, 2, 0, 0, -2, 0, 2, 0]
    returns = [(0, 1, 3, 1), (2, 1, 4, -1), (0, 5, 6, -1), (7, 5, 8, -1), (9, 5, 10, 1)]
    children = [(0, 1, 1), (0, 5, -1), (5, 7, 1), (5, 9, -1)]
    n = len(side)
    x = n + len(WITNESSES)
    y = x + 1
    witnesses = [
        (x if i == -1 else y if i == -2 else i, w, a, b)
        for i, w, a, b in WITNESSES
    ]
    f, e = sampling(side, returns, children, witnesses, extra=2)
    for i, j, d in [(0, 1, 1), (1, 0, 2), (0, 5, -2), (2, 4, 2),
                    (1, 4, -2), (0, 2, 2), (2, 0, 1), (2, 1, -1)]:
        f.append([e(i, j, d)])
    for i, j, m in [(x, 0, 11), (11, 3, 11), (12, 5, 11), (13, 6, 11),
                    (y, 5, 14), (14, 9, 14), (15, 10, 14)]:
        for k, d in product(range(m), A):
            f.append([-e(j, k, d), e(i, k, d)])
    for p, k, w, s in [(x, 1, 11, 1), (x, 12, 13, -1), (y, 14, 15, -1)]:
        f.append([e(p, k, s)])
        f.append([e(p, w, -side[k])])
        for a, b, c in bad:
            if a == -side[k]:
                for i in range(n):
                    f.append([-e(k, i, b), -e(w, i, c)])
            if b == -side[k]:
                for i in range(y + 1):
                    f.append([-e(i, w, a), -e(i, k, c)])
        for i, j, d in children:
            f.append([-e(i, w, d), e(j, w, -side[j])])
    return f


if __name__ == "__main__":
    clauses = problem()
    indices, proof = json.loads((HERE / "paired.json").read_text())
    if not replay([clauses[i] for i in indices], proof):
        raise ValueError("Invalid certificate")
    print(len(clauses), len(indices), len(proof))
