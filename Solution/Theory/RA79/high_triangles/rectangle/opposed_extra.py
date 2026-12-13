"""Marks at all returns on the separated edge in opposed.py."""

import gzip
import json
from itertools import product
from pathlib import Path
import sys

from opposed import A, R, JOINT, MIDDLES, ROWS, close, fits, link, tables, word

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import replay, sampling


def extensions(matrix):
    # Insert the third middle V as column 5. Only the cases with a red mark
    # on one of its endpoints remain to be considered.
    joint = JOINT + [(0, 5, 2), (5, 3, 2)]
    middles = MIDDLES + (5,)
    candidates = [x + (d,) for x in ROWS for d in A]
    for (h, n), w, t in product([(2, -1), (1, -2), (1, -1)], A, A):
        column = (h, 2, w, n, t)
        first = tuple(x + (d,) for x, d in zip(matrix, column))
        for v in candidates:
            if v[5] in R:
                continue
            extended = first + (v,)
            if not fits(v, extended, joint, middles):
                continue
            if not all(fits(x, extended, joint, middles) for x in first):
                continue
            if not all(link(extended[i], extended[j], r) for i, j, r in joint):
                continue
            allowed = close(extended, candidates, joint, middles)
            if allowed is not None:
                yield extended, allowed


def problem():
    # H,L,W,N,T,V,K,D.
    side = [2, -2, 0, -2, 0, 0, 2, 0]
    children = [(3, 6, -1)]
    returns = [(0, 1, 2, 1), (0, 3, 4, -1), (0, 3, 5, -1), (6, 3, 7, 1)]
    witnesses = [(0, 5, 1, -1), (3, 5, 1, 1), (3, 5, -1, 1), (3, 5, -1, -1)]
    f, e = sampling(side, returns, children, witnesses)
    for i, j, d in [(0, 1, 1), (1, 0, -1), (0, 2, -1), (1, 2, -2),
                    (1, 3, 1), (3, 1, -1), (0, 3, -1), (3, 0, 1),
                    (0, 4, 2), (3, 4, -2), (3, 5, -1), (5, 2, 1)]:
        f.append([e(i, j, d)])
    for i in range(len(side)):
        f.append([-e(0, i, 2), -e(1, i, -2)])
    return f


if __name__ == '__main__':
    with gzip.open(HERE / 'opposed_extra.json.gz', 'rt') as handle:
        indices, hints = json.load(handle)
    clauses = problem()
    if not replay([clauses[i] for i in indices], hints):
        raise ValueError('invalid proof')
    print(len(clauses), len(indices), len(hints))
    for m in tables():
        if close(m) is not None:
            for matrix, labels in extensions(m):
                print(*(word(row) for row in matrix), labels)
