"""Uniform signed rectangles from a second separated partner."""
import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import A, R, bad, replay


PATHS = {
    "HL": (0, 1, (), (2,)),
    "KH": (3, 0, (), (8,)),
    "LK": (1, 3, (), (2,)),
    "NH": (5, 0, (5,), (2,)),
    "LN": (1, 5, (5,), (2,)),
    "PH": (7, 0, (7,), (2, 4)),
    "LP": (1, 7, (7,), (2, 8)),
}
MODES = ("wrong", "table", *PATHS)


def problem(mode):
    # H,L,W,K,V,N,S,P,T. V separates K from L.
    side = [2, -2, 0, 2, 0, -2, 0, 2, 0]
    returns = [(0, 1, 2), (3, 1, 4), (0, 5, 6), (7, 1, 8)]
    children = [(0, 5, -1), (1, 7, 1)]
    if mode == "wrong":
        parents, middles = (), ()
    elif mode == "table":
        parents, middles = (5, 7), (2, 4)
    else:
        i0, j0, parents, middles = PATHS[mode]
        z0 = len(side)
        side.append(0)
    choices = product(parents, R)
    extra = [(i, w, a, b) for h, l, w in returns if w in middles
             for i, a, b in product((h, l), R, R)]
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
    add(e(0, 2, -1))
    add(e(3, 4, 2))
    add(e(1, 4, -2))
    joint(0, 3, 1 if mode == "wrong" else -1)
    for w in probes:
        add(-e(0, w, 2), -e(1, w, -2))
    if mode == "table":
        add(-e(0, 3, -1), -e(3, 0, 1), -e(1, 3, 1), -e(3, 1, -1),
            -e(3, 2, -2), -e(0, 4, -2), -e(0, 5, -1), -e(5, 0, 1),
            -e(1, 5, 1), -e(5, 1, -1), -e(1, 7, 1), -e(7, 1, -1),
            -e(7, 0, 1), -e(0, 7, -1), -e(0, 6, 2), -e(5, 6, -2),
            -e(3, 7, 2), -e(7, 3, 2), -e(3, 5, -2), -e(5, 3, 2))
    elif mode in PATHS:
        joint(i0, z0, 1)
        joint(z0, j0, 1)
    return f


if __name__ == '__main__':
    with gzip.open(HERE / 'contact.json.gz', 'rt') as handle:
        proofs = json.load(handle)
    for mode in MODES:
        f = problem(mode)
        indices, hints = proofs[mode]
        if not replay([f[i] for i in indices], hints):
            raise ValueError('invalid proof')
        print(mode, len(f), len(indices), len(hints))
