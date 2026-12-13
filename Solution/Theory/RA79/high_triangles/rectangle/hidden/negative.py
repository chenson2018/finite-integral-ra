"""An ordered path through a witness determines the signs at a reciprocal target."""

from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "parallel"))
from turns import A, R, bad, replay, sampling


def problem():
    # H L W N V B S T Z K D Q E J F U G P C
    ends = [2, -2, 0, -2, 0, 2, 0, 0, 0, 2, 0, -2, 0, 2, 0, 2, 0, -2, 0]
    returns = [(0, 1, 2, 1), (0, 3, 4, -1), (13, 1, 14, 1)]
    children = [(0, 1, 1), (0, 3, -1), (8, 9, -1), (8, 11, -1), (1, 13, -1)]
    cols = range(len(ends))
    x, y, z = 19, 20, 21
    witnesses = [(x, z, -1, 1), (z, y, -1, 1),
                 (15, 16, -1, 1), (15, 16, -1, -1),
                 (x, 18, -1, 1), (x, 18, -1, -1), (17, 18, 1, 1)]
    rows = range(22 + len(witnesses))
    f, e = sampling(ends, returns, children, [], extra=3 + len(witnesses))

    def add(*c):
        f.append(list(c))

    def last(i, j, d):
        for a, b, c in bad:
            if a == d:
                for k in cols:
                    add(-e(j, k, b), -e(i, k, c))

    def joint(i, j, d):
        last(i, j, d)
        for a, b, c in bad:
            if b == d:
                for k in rows:
                    add(-e(k, i, a), -e(k, j, c))

    for i, j, d in [(0, 1, 1), (1, 0, 2), (0, 7, 2), (3, 7, -2),
                    (5, 6, 2), (1, 6, -2)]:
        add(e(i, j, d))
    for i, j in [(0, 3), (3, 0), (1, 5), (5, 1)]:
        add(e(i, j, 1), e(i, j, -1))
    add(-e(3, 0, 1), -e(0, 3, -1))
    add(-e(1, 13, 2), -e(13, 1, -2))

    # Coupled path H to Z to L, and the two choices at Z.
    joint(0, 8, 1)
    joint(8, 1, 1)
    for j in (9, 11):
        joint(8, j, -1)
        joint(8, j + 1, -ends[j])
        joint(j + 1, j, -ends[j])

    for p, q in [(x, 0), (y, 1), (z, 8), (15, 13), (16, 14), (17, 3), (18, 4)]:
        for j, d in product(range(15), A):
            add(-e(q, j, d), e(p, j, d))
    last(x, y, -2)
    last(x, z, 1)
    last(z, y, 1)
    for p, j in [(y, 15), (x, 17)]:
        add(e(p, j, -1))
        add(e(p, j + 1, -ends[j]))
        joint(j + 1, j, -ends[j])

    for w in (6, 7, 16, 18):
        for i, j, d in product(rows, cols, R):
            if ends[j]:
                add(-e(i, w, d), -e(i, j, d), e(j, w, -ends[j]))
    for k, (i, j, a, b) in enumerate(witnesses, 22):
        last(i, k, a)
        last(j, k, b)
    return f


if __name__ == "__main__":
    indices, hints = json.loads((HERE / "negative.json").read_text())
    clauses = problem()
    if not replay([clauses[i] for i in indices], hints):
        raise ValueError("Invalid conflict proof")
    print(len(clauses), len(indices), len(hints))
