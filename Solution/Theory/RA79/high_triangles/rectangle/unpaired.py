"""Mixed signs and a reciprocal triangle at a high probe with no separator."""
import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import A, R, bad, replay


MODES = ("sign", "miss", "triangle")


def problem(mode):
    # H,L,W,N,V,K,T. K is a negative high companion of N.
    side = [2, -2, 0, -2, 0, 2, 0]
    returns = [(0, 1, 2), (0, 3, 4), (5, 3, 6)]
    children = [(0, 1, 1), (0, 3, -1), (3, 5, -1)]
    if mode == "finish":
        choices = []
        extra = []
    elif mode == "sign":
        side.extend([2, 2])
        choices = [(1, 1), (3, 1)]
        extra = [
            (1, 2, 1, 1), (0, 4, 1, -1), (0, 4, -1, -1),
            (3, 4, 1, 1), (3, 4, -1, 1), (3, 4, -1, -1),
        ]
    elif mode == "miss":
        side.extend([-2, -2, -2, -2])
        choices = [(1, 1), (1, -1), (5, 1), (5, -1), (9, 1), (10, -1)]
        extra = [(0, 2, 1, -1), (3, 6, 1, 1), (3, 6, 1, -1), (3, 6, -1, -1)]
    elif mode == "triangle":
        side.extend([2, 2, 2, 2])
        choices = [(1, 1), (5, 1), (5, -1)]
        extra = [(1, 2, 1, 1), (3, 4, 1, -1), (3, 4, -1, -1)]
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

    for w, j in product(probes, ends):
        if side[j] == -2:
            add(-e(0, w, 2), -e(j, w, -2))
    add(e(0, 3, -1))
    add(e(0, 4, 2))
    if mode == "finish":
        for i, j, d in [
            (0, 1, -2), (1, 0, -1), (0, 2, -1), (3, 0, 1),
            (1, 3, 1), (3, 1, -1), (5, 0, -1), (0, 5, 1),
            (5, 3, 1), (3, 5, -1), (5, 6, 2), (3, 6, -2),
            (1, 2, -2), (3, 2, 2), (1, 4, 2), (3, 4, -1),
        ]:
            add(e(i, j, d))
        add(-e(5, 2, -2), -e(5, 4, -2), -e(2, 4, 1))
        return f
    joint(7, 8, 1)
    if mode == "sign":
        add(e(0, 1, 1))
        add(e(1, 0, -1))
        add(e(0, 2, 2))
        add(e(7, 0, 2))
        add(e(8, 0, 2))
    else:
        add(e(3, 0, 1))
        joint(9, 10, 1)
        if mode == "miss":
            add(e(0, 1, -1))
            add(e(0, 2, 2))
            add(e(7, 4, 2))
            add(e(8, 4, 2))
            add(e(9, 4, -1))
            add(e(10, 4, 1))
        else:
            add(e(0, 1, -2))
            add(e(0, 2, -1))
            add(e(7, 0, 2))
            add(e(8, 0, 2))
            for i, j in product((9, 10), (0, 5)):
                add(-e(i, j, -1))
            add(-e(1, 0, -1), -e(1, 3, 1), -e(3, 1, -1),
                -e(5, 0, -1), -e(0, 5, 1), -e(5, 3, 1), -e(3, 5, -1),
                -e(5, 6, 2), -e(3, 6, -2), -e(1, 2, -2),
                -e(3, 2, 2), -e(1, 4, 2), -e(3, 4, -1))
    return f
if __name__ == '__main__':
    with gzip.open(HERE / 'unpaired.json.gz', 'rt') as handle:
        proofs = json.load(handle)
    for mode in MODES:
        f = problem(mode)
        indices, hints = proofs[mode]
        if not replay([f[i] for i in indices], hints):
            raise ValueError('invalid proof')
        print(mode, len(f), len(indices), len(hints))

    # Split on the negative labels W to V and T to V, then
    # exclude the remaining positive label W to V under the denial.
    f = problem("finish")
    hints = [[-74, -186], [-186], [-73]]
    if not replay(f, hints):
        raise ValueError('invalid final deductions')
    print("finish", len(f), len(f), len(hints))
