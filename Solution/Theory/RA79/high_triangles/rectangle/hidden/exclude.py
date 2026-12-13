"""Excluding the two parallel pairs at a joint red pair with two ordered misses."""
from itertools import combinations, product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "parallel"))
from turns import A, R, bad, replay, sampling
from octahedron import legal


def problem(witnesses):
    # H L W A S B T N V P D J E U C Q G
    side = [2, -2, 0, -2, 0, 2, 0, -2, 0, 2, 0, 2, 0, -2, 0, 2, 0]
    returns = [(0, 1, 2, 1), (0, 3, 4, 1), (5, 1, 6, -1),
               (0, 7, 8, -1), (9, 1, 10, -1), (11, 3, 12, 1)]
    children = [(0, 7, -1), (1, 9, 1), (3, 11, -1)]
    n = len(side)
    x = n + len(witnesses)
    y, z = x + 1, x + 2
    rows = {0: x, 1: y, 5: z}
    joint = [(rows[-i - 1] if i < 0 else i, w, a, b)
             for i, w, a, b in witnesses if w >= 0]
    later = [(rows[-i - 1], -w - 1, a, b) for i, w, a, b in witnesses if w < 0]
    f, e = sampling(side, returns, children, joint, extra=3 + len(later))
    for i, j, d in [(0, 1, -2), (1, 0, 2), (0, 3, 1), (3, 0, 1),
                    (0, 4, 2), (3, 4, -2), (1, 5, -1), (5, 1, -1),
                    (1, 6, -2), (5, 6, 2), (2, 0, 1), (2, 1, -1),
                    (1, 4, -1), (x, 13, -1), (x, 14, 2), (y, 15, 1), (y, 16, -2)]:
        f.append([e(i, j, d)])
    for i, j, d in children:
        f.append([-e(i, j, -d), -e(j, i, side[i])])
    for i, j, m in [(x, 0, 13), (13, 7, 13), (14, 8, 13),
                    (y, 1, 15), (15, 9, 15), (16, 10, 15), (z, 5, 17)]:
        for k, d in product(range(m), A):
            f.append([-e(j, k, d), e(i, k, d)])
    for w, j, d in [(14, 13, 2), (16, 15, -2)]:
        for a, b, c in bad:
            if a == d:
                for k in range(n):
                    f.append([-e(j, k, b), -e(w, k, c)])
            if b == d:
                for k in range(z + 1):
                    f.append([-e(k, w, a), -e(k, j, c)])
        for i, k, r in children:
            f.append([-e(i, w, r), e(k, w, -side[k])])
    for i, j in combinations(rows, 2):
        for a, b, c in bad:
            for k in range(n):
                f.append([-e(rows[i], j, a), -e(rows[j], k, b), -e(rows[i], k, c)])
    for u, (p, j, r, s) in enumerate(later, n + len(joint)):
        guard = [e(p, j, d) for d in A if not legal(d, s, r)]
        for i, d in [(p, r), (rows[j], s)]:
            for a, b, c in bad:
                if a == d:
                    for k in range(n):
                        f.append(guard + [-e(u, k, b), -e(i, k, c)])
    return f


if __name__ == "__main__":
    witnesses, indices, proof = json.loads((HERE / "exclude.json").read_text())
    clauses = problem(witnesses)
    if not replay([clauses[i] for i in indices], proof):
        raise ValueError("Invalid certificate")
    print(len(clauses), len(indices), len(proof))
