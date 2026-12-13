"""Every reciprocal crossing has a separator."""
from itertools import product
import json
from pathlib import Path

from turns import A, R, bad, replay, sampling


def problem(case):
    # H,L,W,N,V,J,T,P,S
    ends = [2, -2, 0, -2, 0, 2, 0, 2, 0]
    returns = [(0, 1, 2, 1), (0, 3, 4, -1), (5, 3, 6, 1), (7, 1, 8, -1)]
    children = [(0, 3, -1), (3, 5, -1), (1, 7, 1)]
    if case == 0:
        ends.extend([-2, 0, -2, 0, 2])
        children.extend([(7, 9, 1), (7, 11, -1)])
        returns.extend([(7, 9, 10, 1), (7, 11, 12, -1)])
        witnesses = [(0, 2, -1, 1), (0, 4, 1, -1), (4, 3, 1, -1), (6, 3, 1, -1)]
    else:
        ends.extend([2, -2, 0])
        children.append((9, 10, -1))
        returns.append((9, 10, 11, -1))
        witnesses = [(0, 2, -1, -1)]
    f, e = sampling(ends, returns, children, witnesses, overlap=case == 1,
                    extra=6 if case == 0 else 0)
    facts = [(0, 1, 1), (1, 0, -1), (0, 2, -1), (1, 2, -2),
             (0, 3, -1), (1, 3, 1), (3, 1, -1), (0, 4, 2), (3, 4, -2), (3, 0, 1)]
    for i, j, d in facts:
        f.append([e(i, j, d)])
    for i in range(len(ends)):
        f.append([-e(0, i, 2), -e(1, i, -2)])

    if case == 1:
        for i, j, d in [(2, 0, -1), (2, 4, 1), (9, 0, 1), (0, 9, 2)]:
            f.append([e(i, j, d)])
        return f

    f.append([-e(2, 0, -1), -e(2, 4, 1)])
    # Keep the high target U at a low sample y on the joint side w < y.
    u, y, w = 13, 18, 19
    f.append([e(y, u, 1)])
    for i, j in ((y, 1), (w, 2), (u, 7)):
        for k, d in product(range(u), A):
            f.append([-e(j, k, d), e(i, k, d)])
    for a, b, c in bad:
        if a == 2:
            for k in range(len(ends)):
                f.append([-e(y, k, b), -e(w, k, c)])
    for z, (r, s) in enumerate(product(R, R), w + 1):
        for i, d in ((y, r), (w, s)):
            for a, b, c in bad:
                if a == d:
                    for k in range(len(ends)):
                        f.append([-e(z, k, b), -e(i, k, c)])
    return f


if __name__ == "__main__":
    proofs = json.loads(Path(__file__).with_suffix(".json").read_text())
    for case in (0, 1):
        f = problem(case)
        if not replay(f, proofs[case]):
            raise ValueError("Invalid proof")
        print(case, len(f), len(proofs[case]))
