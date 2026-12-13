"""Finding a separated pair with opposite red signs in the two orders."""

from itertools import product, permutations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import A, R, bad, replay, sampling
from octahedron import legal


def problem():
    steps = [(0, 1), (0, -1), (3, -1), (1, 1), (7, 1)]
    witnesses = [(0, 5, 1, -1), (1, 2, 1, 1), (3, 0, -1, -1), (3, 4, -1, 1)]
    side = [2]
    returns, children = [], []
    for i, d in steps:
        j = len(side)
        side.extend([-side[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if side[i] == 2 else (j, i, j + 1, -d))
    f, e = sampling(side, returns, children, [], overlap=True, extra=len(witnesses))
    n = len(side)
    for z, (i, j, x, y) in enumerate(witnesses, n):
        # Ordered samples require this witness when the triangle is legal.
        guard = [e(i, j, d) for d in A if not legal(d, y, x)]
        if (i, j) == (3, 4):
            # N and V also have a coupled blue comparison.
            guard = []
        for p, r in ((i, x), (j, y)):
            for a, b, c in bad:
                if r == a:
                    for k in range(n):
                        f.append(guard + [-e(p, k, c), -e(z, k, b)])
        for h, l, w, _ in returns:
            for a, b, c in permutations((h, l, w)):
                for p, r in product(range(n), R):
                    f.append(
                        [
                            -e(z, a, r),
                            -e(z, c, -r),
                            -e(p, b, -r),
                            -e(p, c, r),
                            e(z, p, r),
                        ]
                    )
    facts = [
        (0, 1, 1),
        (1, 0, -1),
        (0, 2, -1),
        (1, 2, -2),
        (1, 3, 1),
        (3, 1, -1),
        (5, 6, 2),
        (3, 6, -2),
        (5, 1, -2),
        (1, 5, 2),
        (0, 3, -1),
    ]
    for i, j, d in facts:
        f.append([e(i, j, d)])
    f.append([-e(7, 1, -1), -e(1, 7, -1)])
    f.append([-e(3, 0, 1), -e(3, 5, 1), -e(5, 3, 1)])
    for h, l, w in product(range(len(side)), repeat=3):
        if side[h] == 2 and side[l] == -2 and side[w] == 0:
            for d in R:
                f.append([-e(h, w, 2), -e(l, w, -2), -e(h, l, d), -e(l, h, -d)])
    return f


if __name__ == "__main__":
    clauses = problem()
    indices, proof = json.loads((HERE / "opposite.json").read_text())
    if not replay([clauses[i] for i in indices], proof):
        raise ValueError("Invalid certificate")
    print(len(clauses), len(indices), len(proof))
