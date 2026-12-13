"""A missed conditional companion controls the opposite sign."""

from pathlib import Path
from itertools import product
import sys
import json

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import A, R, bad, sampling, replay


def problem():
    # H L W N V B T S Z A
    ends = [2, -2, 0, -2, 0, 2, 0, 0, 0, -2]
    returns = [(0, 1, 2, 1), (0, 3, 4, -1)]
    children = [(0, 1, 1), (0, 3, -1)]
    pairs = [(5, 6, 2), (6, 1, 2), (0, 7, 2), (7, 9, 2), (0, 8, 1), (8, 1, 1)]
    for b, d in product((-2,), R):
        j = len(ends)
        ends.extend([b, 0])
        children.append((8, j, d))
        pairs.extend([(8, j, d), (8, j + 1, -b), (j + 1, j, -b)])
    for i, d in product((1, 3, 5, 9), R):
        j = len(ends)
        ends.extend([-ends[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if ends[i] == 2 else (j, i, j + 1, -d))

    early = len(ends)
    copies = []
    bounded = [6, 7]
    for p in (0, 1, 8):
        for i, j, d in children:
            if p != i:
                continue
            k = j
            if j != 1:
                k = len(ends)
                ends.append(ends[j])
            w = len(ends)
            ends.append(0)
            copies.append((p, j, d, k, w))
            pairs.append((w, k, -ends[k]))
            bounded.append(w)
    n = len(ends)
    x, y, z = n, n + 1, n + 2
    witnesses = [
        (x, y, 1, 1), (0, 2, -1, 1), (0, 2, -1, -1), (0, 4, 1, -1),
        (3, 4, 1, 1), (3, 4, -1, 1), (3, 4, -1, -1), (16, 17, -1, 1),
        (20, 21, 1, 1), (20, 21, -1, -1), (9, 27, 1, -1), (9, 29, 1, 1),
        (x, 30, -1, 1), (x, 32, 1, -1)
    ]
    rows = range(z + 1 + len(witnesses))
    f, e = sampling(ends, returns, children, [], extra=3 + len(witnesses))
    for v, (i, j, r, s) in enumerate(witnesses, z + 1):
        for u, d in ((i, r), (j, s)):
            for a, b, c in bad:
                if a == d:
                    for k in range(n):
                        f.append([-e(u, k, c), -e(v, k, b)])
    for i, j, d in [(0, 1, 1), (1, 0, 2), (0, 3, -2),
                    (0, 7, 2), (9, 7, -2), (5, 6, 2), (1, 6, -2)]:
        f.append([e(i, j, d)])

    def inherit(i, p):
        for k, d in product(range(early), A):
            f.append([-e(p, k, d), e(i, k, d)])

    sample = {0: x, 1: y, 8: z}
    for p, i in sample.items():
        inherit(i, p)
    for p, j, d, k, w in copies:
        if k != j:
            inherit(k, j)
        inherit(w, j + 1)
        f.append([e(sample[p], k, d)])
        f.append([e(sample[p], w, -ends[k])])
    for i, j, d in pairs + [(x, y, -2), (x, z, 1), (z, y, 1)]:
        for a, b, c in bad:
            if a == d:
                for k in range(n):
                    f.append([-e(j, k, b), -e(i, k, c)])
            if b == d and i < n:
                for k in rows:
                    f.append([-e(k, i, a), -e(k, j, c)])
    for w in bounded:
        for i, j, d in product(rows, range(n), R):
            if ends[j]:
                f.append([-e(i, w, d), -e(i, j, d), e(j, w, -ends[j])])
        for i, j, d in children:
            f.append([-e(i, w, d), e(j, w, -ends[j])])
    return f


if __name__ == "__main__":
    clauses = problem()
    indices, proof = json.loads((HERE / "forced.json").read_text())
    if not replay([clauses[i] for i in indices], proof):
        raise ValueError("Invalid certificate")
    print(len(clauses), len(indices), len(proof))
