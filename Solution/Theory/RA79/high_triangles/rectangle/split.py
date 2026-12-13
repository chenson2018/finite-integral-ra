"""Separated companions without a red rectangle."""
import gzip
import json
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import A, R, bad, replay


MODES = ("bound", "separate")


def problem(mode):
    # H,L,W,N,V,P,T,Z.
    side = [2, -2, 0, -2, 0, 2, 0, 0]
    children = [(0, 3, -1), (1, 5, 1)]
    returns = [(0, 1, 2), (0, 3, 4), (5, 1, 6)]
    extra = []
    if mode == "bound":
        side[7] = -2
        side.append(0)
        returns.append((0, 7, 8))
    elif mode == "separate":
        side.append(2)
        for i, r in [(3, 1), (3, -1), (5, 1), (8, 1)]:
            j = len(side)
            side.extend((-side[i], 0))
            children.append((i, j, r))
            h, l = (i, j) if side[i] == 2 else (j, i)
            returns.append((h, l, j+1))
        extra = [(0, 2, -1, 1), (3, 4, 1, -1)]
    else:
        raise ValueError(mode)
    n = len(side)
    probes = range(n)
    rows = range(n + len(extra))
    ends = [i for i in probes if side[i]]
    f = []

    def add(*c):
        f.append(list(c))

    def e(i, j, r):
        if i not in rows or j not in probes:
            raise IndexError((i, j))
        return 1 + 4*(i*n+j) + A.index(r)

    for i, j in product(rows, probes):
        labels = [e(i, j, r) for r in A]
        add(*labels)
        for a, b in combinations(labels, 2):
            add(-a, -b)
        if side[j]:
            add(-e(i, j, -side[j]))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
    for i, j, k in product(rows, probes, probes):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))

    def joint(i, j, label):
        for a, b, c in bad:
            if a == label:
                for k in probes:
                    add(-e(j, k, b), -e(i, k, c))
            if b == label:
                for k in rows:
                    add(-e(k, i, a), -e(k, j, c))

    for i, j, r in children:
        joint(i, j, r)
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        for i, j, r in product(rows, ends, R):
            add(-e(i, w, r), -e(i, j, r), e(j, w, -side[j]))
        for i, j, r in children:
            add(-e(i, w, r), e(j, w, -side[j]))
    for z, (i, w, r, s) in enumerate(extra, n):
        for row, sign in ((i, r), (w, s)):
            for a, b, c in bad:
                if a == sign:
                    for k in probes:
                        add(-e(z, k, b), -e(row, k, c))

    for i, j, r in [(0, 1, 1), (1, 0, -1), (0, 2, -1), (1, 2, -2),
                    (0, 3, -1), (0, 4, 2), (1, 4, 2), (1, 5, -1),
                    (1, 6, -2), (1, 3, 1), (3, 1, -1), (0, 5, 2), (5, 0, 2)]:
        add(e(i, j, r))
    joint(0, 7, 1)
    joint(7, 1, 1)
    for i in probes:
        add(-e(0, i, 2), -e(1, i, -2))

    if mode == "separate":
        add(e(8, 7, -2))
        for i, j, r in product(rows, ends, R):
            add(-e(i, 7, r), -e(i, j, r), e(j, 7, -side[j]))

        add(-e(3, 4, -2), -e(5, 6, 2))
    return f


if __name__ == '__main__':
    with gzip.open(HERE / 'split.json.gz', 'rt') as handle:
        proofs = json.load(handle)
    for mode in MODES:
        f = problem(mode)
        indices, hints = proofs[mode]
        if not replay([f[i] for i in indices], hints):
            raise ValueError('invalid proof')
        print(mode, len(f), len(indices), len(hints))
