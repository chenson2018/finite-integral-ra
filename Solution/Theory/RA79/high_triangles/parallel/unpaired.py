"""Mixed ordered signs at a probe with no reciprocal partner."""
import gzip
import json

from turns import HERE, R, replay, sampling


def problem(case):
    # High H, low L,N. Case 1 adds high partners P,Q of L,N.
    side = [2, -2, -2]
    edges = [(0, 1, 1), (0, 2, -1)] if case < 2 else [(1, 0, 1), (2, 0, -1)]
    base = [(0, 1, 1), (0, 2, -1)] if case < 2 else [(0, 1, -1), (0, 2, 1)]
    if case == 1:
        side.extend([2, 2])
        for h, l, d in ((3, 1, -1), (4, 2, 1)):
            edges.extend([(h, l, d), (l, h, d)])
            base.append((h, l, d))
    returns = []
    for h, l, d in base:
        returns.append((h, l, len(side), d))
        side.append(0)
    options = [
        [2, 3, 4, 5, 10, 11, 12, 15, 17],
        [2, 5, 9],
        [0, 1, 3, 4, 6, 9, 12, 14],
    ]
    child = {}
    children = []
    for k in options[case]:
        i = k // 2 if case == 1 or k < 6 else child[(k - 6) // 2]
        j = child[k] = len(side)
        d = R[k % 2]
        side.extend([-side[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j+1, d) if side[i] == 2 else (j, i, j+1, -d))
    witnesses = [
        [(0, 3, 1, 1), (0, 3, -1, 1), (0, 3, -1, -1), (3, 1, 1, 1),
         (3, 1, 1, -1), (4, 2, 1, 1)],
        [(0, 5, -1, 1), (0, 5, -1, -1), (5, 1, 1, 1), (5, 1, 1, -1),
         (5, 1, -1, -1), (0, 6, 1, 1), (0, 6, 1, -1)],
        [(3, 1, 1, 1), (3, 1, 1, -1), (4, 2, 1, 1), (4, 2, -1, 1)],
    ][case]
    f, e = sampling(side, returns, children, witnesses)
    for i, j, d in edges:
        f.append([e(i, j, d)])
    for i, b in enumerate(side):
        if b == -2:
            f.append([e(i, 0, 2) if case < 2 else e(0, i, -2)])
        if b == 2:
            if case == 0:
                f.append([e(i, 1, -2), e(1, i, 2)])
                f.append([-e(1, i, -1)])
            if case == 2:
                for j, d in ((1, 1), (2, -1)):
                    f.append([e(i, j, -2), e(j, i, 2)])
                    f.append([-e(j, i, -d)])
    return f


if __name__ == "__main__":
    with gzip.open(HERE / "unpaired.json.gz", "rt") as handle:
        proofs = json.load(handle)
    for case in range(3):
        clauses = problem(case)
        proof = proofs[case]
        if not replay(clauses, proof):
            raise ValueError("Invalid certificate")
        print(case, len(clauses), len(proof))
