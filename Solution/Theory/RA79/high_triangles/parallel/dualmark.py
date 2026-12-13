"""A partner seen at a separator of a parallel pair."""

from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from turns import A, R, bad, replay, sampling


def problem():
    # H L W K S N V T Q E J F U G P C
    ends = [2, -2, 0, 2, 0, -2, 0, 0, -2, 0, -2, 0, -2, 0, -2, 0]
    returns = [(0, 1, 2, 1), (3, 1, 4, 1), (3, 5, 6, -1),
               (3, 5, 7, -1), (0, 10, 11, -1)]
    children = [(3, 5, -1), (2, 8, 1), (0, 10, -1)]
    x, y, z = 16, 17, 18
    witnesses = [(x, y, -1, 1), (1, 2, 1, 1), (1, 2, 1, -1),
                 (10, 11, 1, 1), (10, 11, 1, -1)]
    cols = range(len(ends))
    rows = range(19 + len(witnesses))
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

    for i, j, d in [(0, 1, 1), (1, 0, 1), (0, 2, 2), (1, 2, -2),
                    (3, 1, 1), (1, 3, -1), (3, 2, -1), (0, 4, 2),
                    (1, 4, -2), (3, 4, 2), (3, 7, 2), (5, 7, -2),
                    (5, 1, -1), (3, 5, -1), (5, 3, 1)]:
        add(e(i, j, d))
    joint(0, 1, -1)
    joint(2, 8, 1)
    joint(2, 9, 2)
    joint(9, 8, 2)
    for i, j in product(cols, cols):
        if ends[i] == 2 and ends[j] == -2:
            add(-e(i, j, -2), e(j, i, 2))
            add(-e(j, i, 2), e(i, j, -2))

    for p, q in [(x, 0), (y, 1), (z, 2), (12, 10), (13, 11), (14, 8), (15, 9)]:
        for j, d in product(range(12), A):
            add(-e(q, j, d), e(p, j, d))
    last(x, y, 1)
    last(x, z, 2)
    last(z, y, 2)
    for p, j, r in [(x, 12, -1), (z, 14, 1)]:
        add(e(p, j, r))
        add(e(p, j + 1, 2))
        joint(j + 1, j, 2)
        for i, k, d in product(rows, cols, R):
            if ends[k]:
                add(-e(i, j + 1, d), -e(i, k, d), e(k, j + 1, -ends[k]))
    for k, (i, j, a, b) in enumerate(witnesses, 19):
        last(i, k, a)
        last(j, k, b)
    return f


if __name__ == "__main__":
    indices, hints = json.loads((HERE / "dualmark.json").read_text())
    clauses = problem()
    if not replay([clauses[i] for i in indices], hints):
        raise ValueError("Invalid conflict proof")
    print(len(clauses), len(indices), len(hints))
