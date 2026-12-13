"""One-way comparisons under the absence of constant rectangles."""
import gzip
import json
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import R, bad, sampling, replay


def target():
    # P,L,H with [H,L]=+ and H unpaired.
    side = [2, -2, 2, 0, 0]
    returns = [(0, 1, 3, 1), (2, 1, 4, 1)]
    children = []
    for i, d in [(0, 1), (0, -1), (1, 1), (1, -1), (2, -1), (9, 1), (11, 1)]:
        j = len(side)
        side.extend((-side[i], 0))
        children.append((i, j, d))
        returns.append((i, j, j+1, d) if side[i] == 2 else (j, i, j+1, -d))
    witnesses = [(2, 4, 1, 1), (2, 4, -1, 1), (2, 4, -1, -1), (1, 4, 1, 1),
                 (1, 4, 1, -1)]
    f, e = sampling(side, returns, children, witnesses)

    def add(*clause):
        f.append(list(clause))

    n = len(side)
    for a, b, c in bad:
        if a == -1:
            for k in range(n):
                add(-e(1, k, b), -e(0, k, c))
        if b == -1:
            for k in range(n + len(witnesses)):
                add(-e(k, 0, a), -e(k, 1, c))
    for i, j, d in [(2, 1, 1), (1, 2, 2), (2, 3, -1), (0, 3, 2), (1, 3, -2)]:
        add(e(i, j, d))
    for i in range(n):
        if side[i] == -2:
            add(e(i, 2, 2), e(2, i, -2))
        add(-e(2, i, 2), -e(1, i, -2))
    add(-e(0, 1, -1), -e(0, 2, 1))
    return f


def path(sign):
    # H,L,A,K,M,Q.
    side = [2, -2, -2, 2, 2, -2] + [0] * 5
    returns = [(0, 1, 6, 1), (0, 2, 7, -1), (3, 2, 8, -1),
               (4, 1, 9, -1), (4, 5, 10, -1)]
    children = []
    for i, d in product(range(6), R):
        j = len(side)
        side.extend((-side[i], 0))
        children.append((i, j, d))
        returns.append((i, j, j+1, d) if side[i] == 2 else (j, i, j+1, -d))
    witnesses = [(0, 6, 1, -1), (0, 6, -1, 1), (0, 6, -1, -1), (1, 6, 1, 1),
                 (1, 6, 1, -1), (1, 6, -1, 1), (0, 7, 1, 1), (2, 7, 1, 1),
                 (2, 7, -1, 1), (2, 7, -1, -1), (4, 10, 1, -1), (5, 10, -1, 1),
                 (1, 18, 1, 1), (1, 18, 1, -1)]
    f, e = sampling(side, returns, children, witnesses)

    def add(*clause):
        f.append(list(clause))

    n = len(side)
    for i, j in [(3, 2), (4, 5)]:
        for a, b, c in bad:
            if a == 1:
                for k in range(n):
                    add(-e(j, k, b), -e(i, k, c))
            if b == 1:
                for k in range(n + len(witnesses)):
                    add(-e(k, i, a), -e(k, j, c))
    for i, j, d in [(0, 1, 1), (1, 0, 2), (2, 0, 1), (0, 2, -2), (1, 4, 1),
                    (4, 1, -2), (3, 2, sign), (2, 3, sign), (5, 1, 1), (5, 4, -1)]:
        add(e(i, j, d))
    for i in range(n):
        if side[i] == -2:
            add(e(i, 0, 2), e(0, i, -2))
            add(-e(0, i, -1))
        if side[i] == 2:
            add(e(i, 1, -2), e(1, i, 2))
            add(-e(1, i, -1))
    return f


if __name__ == '__main__':
    with gzip.open(HERE / 'source_partner.json.gz', 'rt') as handle:
        proofs = json.load(handle)
    for case in (0, 1, -1):
        f = target() if case == 0 else path(case)
        indices, hints = proofs[str(case)]
        if not replay([f[i] for i in indices], hints):
            raise ValueError('invalid proof')
        print(case, len(f), len(indices), len(hints))
