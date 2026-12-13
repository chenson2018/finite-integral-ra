"""One-way crossings into components with equal reciprocal signs."""
import gzip
import json
from itertools import product

from turns import HERE, R, replay, sampling


def problem(sign):
    side = [2, -2, 2, 2, -2, 2]
    edges = []
    returns = []
    for h, l, p, d in [(0, 1, 2, 1), (3, 4, 5, sign)]:
        edges.extend([(h, l, d), (l, h, 2), (p, l, -d), (l, p, -d)])
        for i, r in ((h, d), (p, -d)):
            returns.append((i, l, len(side), r))
            side.append(0)

    children = []
    for i, d in [(0, -1), (1, 1), (3, -sign), (4, sign)]:
        j = len(side)
        side.extend([-side[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j+1, d) if side[i] == 2 else (j, i, j+1, -d))

    witnesses = [(0, 6, -1, 1), (6, 1, 1, -1), (2, 7, -1, 1)]
    if sign == 1:
        witnesses.extend([(0, 6, -1, -1), (6, 1, -1, -1)])
    else:
        witnesses.extend([(2, 7, -1, -1), (7, 1, -1, 1), (7, 1, -1, -1),
                          (0, 11, 1, 1), (0, 11, 1, -1)])
    f, e = sampling(side, returns, children, witnesses)
    for i, j, d in edges:
        f.append([e(i, j, d)])
    for h, d in ((0, 1), (3, sign)):
        for l, b in enumerate(side):
            if b == -2:
                f.append([e(l, h, 2), e(h, l, -2)])
                f.append([-e(l, h, -d)])
                f.append([-e(h, l, -d)])
    if sign == 1:
        f.append([e(i, j, d) for (i, j), d in product([(1, 4), (2, 5)], R)])
    return f


if __name__ == "__main__":
    with gzip.open(HERE / "same.json.gz", "rt") as handle:
        proofs = json.load(handle)
    for k, sign in enumerate([-1, 1]):
        clauses = problem(sign)
        proof = proofs[k]
        if not replay(clauses, proof):
            raise ValueError("Invalid certificate")
        print(sign, len(clauses), len(proof))
