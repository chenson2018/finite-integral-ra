"""Ordered signs without a red rectangle."""
import gzip
import json
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import A, R, bad, replay


MODES = ("high", "low")


def problem(mode):
    # H,L,W,N,V,P,T are fixed first. W uses H followed by L.
    side = [2, -2, 0, -2, 0, 2, 0]
    children = [(0, 1, 1), (0, 3, -1), (1, 5, 1), (1, 0, -1)]
    returns = [(0, 1, 2), (0, 3, 4), (5, 1, 6)]
    if mode == "high":
        side.extend((-2, 0, 0))
        targets = [(1, 9, 1, 1, 2), (7, 8, -1, 3, 4)]
    elif mode == "low":
        side.extend((2, 0))
        targets = [(7, 8, 1, 5, 6)]
    else:
        raise ValueError(mode)
    n = len(side)
    x, y = n, n + 1
    extra = [(x, y, 1, 1), (1, 2, 1, 1), (1, 6, 1, -1)]
    probes = range(n)
    rows = range(n + 2 + len(extra))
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
    for z, (i, w, r, s) in enumerate(extra, n + 2):
        for row, sign in ((i, r), (w, s)):
            for a, b, c in bad:
                if a == sign:
                    for k in probes:
                        add(-e(z, k, b), -e(row, k, c))

    add(e(0, 1, 1))
    add(e(1, 0, -1))
    add(e(5, 0, 2))

    def inherit(i, parent):
        for j, d in product(range(7), A):
            add(-e(parent, j, d), e(i, j, d))

    inherit(x, 0)
    inherit(y, 1)
    for a, b, c in bad:
        if a == -2:
            for k in probes:
                add(-e(y, k, b), -e(x, k, c))
    v = x if mode == "high" else y
    for u, w, r, j, m in targets:
        inherit(u, j)
        inherit(w, m)
        add(e(v, u, r))
        add(e(v, w, -side[u]))
        joint(w, u, -side[u])
        for i, k, d in product(rows, ends, R):
            add(-e(i, w, d), -e(i, k, d), e(k, w, -side[k]))
    if mode == "high":
        add(-e(1, 5, -1))
    else:
        add(-e(0, 3, -1), -e(0, 4, 2), -e(1, 4, 2))
    return f


if __name__ == '__main__':
    with gzip.open(HERE / 'late.json.gz', 'rt') as handle:
        proofs = json.load(handle)
    for mode in MODES:
        f = problem(mode)
        indices, hints = proofs[mode]
        if not replay([f[i] for i in indices], hints):
            raise ValueError('invalid proof')
        print(mode, len(f), len(indices), len(hints))
