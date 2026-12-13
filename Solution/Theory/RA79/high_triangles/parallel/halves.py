"""Paired targets of one-way crossings cannot be at both ends."""
import gzip
import json

from turns import HERE, R, replay, sampling


def problem(sign):
    side = [2, -2, 2, -2, 2, -2]
    edges = []
    for h, l, p, d in [(0, 1, 2, 1), (3, 4, 5, sign)]:
        edges.extend([(h, l, d), (l, h, side[h]), (p, l, -d), (l, p, -d)])
    returns = [(0, 1, 6, 1), (2, 1, 7, -1), (4, 3, 8, -sign), (4, 5, 9, -sign)]
    side.extend([0] * 4)
    children = []
    for i, d in [(0, -1), (1, 1), (3, -sign), (4, sign)]:
        j = len(side)
        side.extend([-side[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j+1, d) if side[i] == 2 else (j, i, j+1, -d))

    witnesses = [(0, 6, -1, 1), (6, 1, 1, -1)]
    if sign == 1:
        witnesses.extend([(6, 1, 1, 1), (6, 1, -1, 1), (6, 1, -1, -1),
                          (2, 7, -1, 1), (4, 8, 1, -1)])
    else:
        witnesses.extend([(0, 6, -1, -1), (0, 11, 1, -1), (11, 10, 1, -1)])
    f, e = sampling(side, returns, children, witnesses)
    for i, j, d in edges:
        f.append([e(i, j, d)])
    for h, d in ((0, 1), (3, sign)):
        for l, b in enumerate(side):
            if b == -side[h]:
                f.append([e(l, h, side[h]), e(h, l, b)])
                f.append([-e(l, h, -d)])
                f.append([-e(h, l, -d)])
    return f


if __name__ == "__main__":
    with gzip.open(HERE / "halves.json.gz", "rt") as handle:
        proofs = json.load(handle)
    for k, sign in enumerate([-1, 1]):
        clauses = problem(sign)
        proof = proofs[k]
        if not replay(clauses, proof):
            raise ValueError("Invalid certificate")
        print(sign, len(clauses), len(proof))
