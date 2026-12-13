"""Signs of the partners of a paired low probe hitting an unpaired high probe."""
import gzip
import json

from turns import HERE, A, bad, replay, sampling


def problem(case):
    # High H, low L, high P, low N, high Q.
    side = [2, -2, 2, -2, 2, 0, 0, 0, 0]
    d = -1 if case == 0 else 1
    returns = [(0, 1, 5, 1), (2, 1, 6, -1), (0, 3, 7, -1), (4, 3, 8, d)]
    children = []
    edges = [(0, 1, 1), (1, 0, 2), (2, 1, -1), (1, 2, -1),
             (2, 0, 1), (0, 2, 2), (0, 3, -2), (3, 4, d), (4, 3, d)]
    if case == 0:
        edges.append((3, 0, 1))
        choices = [(0, -1), (9, -1), (1, 1)]
        target = 9
        witnesses = [(7, 3, 1, 1), (7, 3, 1, -1), (7, 3, -1, -1), (11, 12, -1, -1)]
    elif case == 1:
        edges.extend([(3, 0, 2), (4, 0, -1)])
        children.append((0, 3, -1))
        choices = [(1, 1)]
        target = 3
        witnesses = [(5, 1, 1, 1), (5, 1, 1, -1), (5, 1, -1, 1),
                     (5, 1, -1, -1), (6, 1, -1, -1)]

    else:
        edges.append((3, 0, 1))
        choices = [(0, -1), (1, 1), (4, -1), (9, -1)]
        target = 9
        witnesses = [(10, 0, -1, 1)]

    for i, r in choices:
        j = len(side)
        side.extend([-side[i], 0])
        children.append((i, j, r))
        returns.append((i, j, j+1, r) if side[i] == 2 else (j, i, j+1, -r))
    # Ordinary x from H, followed by a low target k and a return middle w.
    k = len(side)
    w = k + 1
    side.extend([-2, 0])
    x = len(side) + len(witnesses)
    edges.extend([(x, k, -1), (x, w, 2)])
    rows = 3 if case == 2 else 1
    f, e = sampling(side, returns, children, witnesses, overlap=case != 1, extra=rows)
    for i, j, r in edges:
        f.append([e(i, j, r)])
    for i, j in [(x, 0), (k, target)]:
        for col in range(k):
            for r in A:
                f.append([-e(j, col, r), e(i, col, r)])
    # Jointly w < k. No return-sign restriction is needed for this new middle.
    for a, b, c in bad:
        if a == 2:
            for i in range(len(side)):
                f.append([-e(k, i, b), -e(w, i, c)])
        if b == 2:
            for i in range(x + rows):
                f.append([-e(i, w, a), -e(i, k, c)])
    if case == 2:
        # y is a sample from N, with y < x. z sends + to x and receives + from y.
        y, z = x + 1, x + 2
        for col in range(k):
            for r in A:
                f.append([-e(3, col, r), e(y, col, r)])
        for i, j, d in ((x, y, -2), (x, z, -1), (y, z, 1)):
            for a, b, c in bad:
                if a == d:
                    for col in range(len(side)):
                        f.append([-e(j, col, b), -e(i, col, c)])
        f.append([-e(2, 4, 1)])
    return f


if __name__ == "__main__":
    with gzip.open(HERE / "partners.json.gz", "rt") as handle:
        proofs = json.load(handle)
    for case in range(3):
        clauses = problem(case)
        proof = proofs[case]
        if not replay(clauses, proof):
            raise ValueError("Invalid certificate")
        print(case, len(clauses), len(proof))
