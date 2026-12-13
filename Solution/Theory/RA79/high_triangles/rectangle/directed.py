"""Directed contacts without a constant rectangle."""
import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import A, R, bad, replay


MODES = ("marks", "positive", "negative", "colour")


def problem(mode, d):
    # H,L,J,W,V,Z,N,S. d is the joint sign from L to J.
    side = [2, -2, 2, 0, 0, 0, -2, 0]
    returns = [(0, 1, 3), (2, 1, 4), (0, 6, 7)]
    children = [(0, 6, -1)]
    extra = [(0, 6, 1, -2)]
    if mode == "marks":
        choices = [(1, 1), (2, 1)]
        extra.extend([(1, 4, -1, -1), (0, 3, 1, 1)])
    elif mode in ("positive", "negative"):
        choices = []
        extra.extend([(0, 3, 1, 1), (0, 3, -1, 1), (0, 3, -1, -1),
                      (2, 4, -1, 1), (1, 4, 1, 1), (1, 4, 1, -1)])
    elif mode == "colour":
        # J is now a positive companion of L. d chooses the mark of H at S.
        children.append((1, 2, 1))
        side.append(-2)
        choices, extra = [], []
        if d == -1:
            side.append(-2)
            choices = [(2, 1), (8, 1), (8, -1), (9, 1), (9, -1)]
            extra = [(0, 3, -1, -1), (1, 3, 1, 1), (2, 4, -1, -1), (1, 4, 1, 1)]
    else:
        raise ValueError(mode)
    for i, r in choices:
        j = len(side)
        children.append((i, j, r))
        side.extend((-side[i], 0))
        h, l = (i, j) if side[i] == 2 else (j, i)
        returns.append((h, l, j+1))
    n = len(side)
    probes = range(n)
    rows = range(n + len(extra))
    ends = [i for i in probes if side[i]]
    f = []

    def add(*c):
        f.append(list(c))

    def e(i, j, r):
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
        for a, b, c in permutations((h, l, w)):
            for i, j, r in product(probes, probes, R):
                add(-e(i, a, r), -e(i, c, -r), -e(j, b, -r), -e(j, c, r), e(i, j, r))
    for z, (i, w, r, s) in enumerate(extra, n):
        for x, sign in ((i, r), (w, s)):
            for a, b, c in bad:
                if a == sign:
                    for k in probes:
                        add(-e(z, k, b), -e(x, k, c))

    add(e(0, 1, 1))
    add(e(1, 0, -1))
    add(e(0, 3, -1))
    add(e(1, 3, -2))
    if mode != "colour":
        joint(2, 1, -d)
    joint(0, 5, 1)
    joint(5, 1, 1)
    for w in probes:
        add(-e(0, w, 2), -e(1, w, -2))
    if mode == "colour":
        if d == 1:
            add(e(0, 7, 1))
            add(e(8, 7, -2))
        else:
            add(e(0, 7, 2))
            joint(8, 9, 1)
            for i in (8, 9):
                add(e(i, 1, -2))
                add(-e(i, 6, 1))
    elif mode == "marks":
        add(-e(1, 4, -2))
    else:
        add(e(1, 4, -2))
        joint(0, 2, 1 if mode == "positive" else -1)
    return f


if __name__ == '__main__':
    with gzip.open(HERE / 'directed.json.gz', 'rt') as handle:
        proofs = json.load(handle)
    for mode, d in product(MODES, R):
        f = problem(mode, d)
        indices, hints = proofs[mode + str(d)]
        if not replay([f[i] for i in indices], hints):
            raise ValueError('invalid proof')
        print(mode, d, len(f), len(indices), len(hints))
