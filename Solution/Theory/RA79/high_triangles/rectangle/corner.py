"""Signs on an incomplete rectangle around an ambiguous edge."""
from itertools import product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import A, R, bad, replay, sampling

WITNESSES = {
    True: [
        (2, 5, 1, 1),
        (1, 5, 1, 1),
        (1, 5, 1, -1),
        (0, 6, 1, 1),
        (0, 6, 1, -1),
        (3, 6, 1, 1),
        (3, 6, 1, -1),
        (11, 12, 1, -1),
        (1, 12, 1, 1),
        (1, 12, 1, -1),
    ],
    False: [
        (0, 6, 1, 1),
        (0, 6, -1, 1),
        (0, 6, -1, -1),
        (3, 6, -1, -1),
        (2, 18, -1, 1),
        (19, 20, 1, -1),
        (3, 20, 1, 1),
        (3, 20, -1, 1),
    ],
}


def problem(parallel):
    # H L K N W T S
    side = [2, -2, 2, -2, 0, 0, 0]
    returns = [(0, 1, 4, 1), (2, 1, 5, 0), (0, 3, 6, 0)]
    children = []
    for i, d in product(range(4), R):
        j = len(side)
        side.extend([-side[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if side[i] == 2 else (j, i, j + 1, -d))
    witnesses = WITNESSES[parallel]
    n = len(side)
    f, e = sampling(side, returns, children, witnesses)
    for i, j, d in [(0, 1, 1), (1, 0, 1 if parallel else -1), (0, 4, 2),
                    (1, 4, -2), (2, 5, 2), (1, 5, -2), (0, 6, 2),
                    (3, 6, -2), (2, 3, -2), (3, 2, 2)]:
        f.append([e(i, j, d)])
    for a, b, c in bad:
        if a == -1:
            for j in range(n):
                f.append([-e(1, j, b), -e(0, j, c)])
        if b == -1:
            for j in range(n + len(witnesses)):
                f.append([-e(j, 0, a), -e(j, 1, c)])
    for i, j, d in children:
        f.append([-e(i, j, side[j])])
        f.append([-e(j, i, side[i])])
    for i, j in product(range(n), repeat=2):
        if side[i] and side[j] == -side[i]:
            f.append([-e(i, j, side[j]), e(j, i, side[i])])
    if parallel:
        f.append([-e(0, 3, 1), -e(1, 2, 1)])
    else:
        for d in R:
            f.append([-e(0, 3, d), -e(1, 2, d)])
    return f


if __name__ == "__main__":
    data = json.loads((HERE / "corner.json").read_text())
    for parallel in (True, False):
        f = problem(parallel)
        indices, proof = data[str(parallel)]
        if not replay([f[i] for i in indices], proof):
            raise ValueError("Invalid certificate")
        print(parallel, len(f), len(indices), len(proof))
