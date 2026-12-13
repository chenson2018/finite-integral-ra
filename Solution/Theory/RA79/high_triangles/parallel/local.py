"""Both joint signs force every return to separate the reciprocal pair."""
from itertools import product
import json
from pathlib import Path

from turns import A, bad, replay, sampling


def problem():
    # H,L,W,N,V,J,T,K,S,Q,D,U
    ends = [2, -2, 0, -2, 0, 2, 0, 2, 0, -2, 0, -2]
    returns = [(0, 1, 2, 1), (0, 3, 4, -1), (5, 3, 6, 1),
               (7, 3, 8, -1), (5, 9, 10, -1)]
    children = [(0, 3, -1), (3, 5, -1), (3, 7, 1), (5, 9, -1)]
    witnesses = [(0, 4, 1, -1), (4, 3, 1, -1),
                 (0, 4, -1, -1), (4, 3, -1, -1)]
    f, e = sampling(ends, returns, children, witnesses, extra=2)
    x, y, u = 16, 17, 11
    for i, j, d in [(0, 1, 1), (1, 0, -1), (0, 2, -1), (1, 2, -2), (x, u, -1)]:
        f.append([e(i, j, d)])
    for i, j in [(x, 0), (y, 1), (u, 3)]:
        for k, d in product(range(u), A):
            f.append([-e(j, k, d), e(i, k, d)])
    # The negative joint edge H,L and an actual sample x,y from it.
    for a, b, c in bad:
        if a == -1:
            for k in range(12):
                f.append([-e(y, k, b), -e(x, k, c)])
                f.append([-e(1, k, b), -e(0, k, c)])
        if b == -1:
            for k in range(18):
                f.append([-e(k, 0, a), -e(k, 1, c)])
    return f


if __name__ == "__main__":
    proof = json.loads(Path(__file__).with_suffix(".json").read_text())
    clauses = problem()
    if not replay(clauses, proof):
        raise ValueError("Invalid proof")
    print(len(clauses), len(proof))
