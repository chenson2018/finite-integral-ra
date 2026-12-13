"""All returns separate if no red rectangle has constant sign."""
import gzip
import json
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import A, R, bad, replay


def problem():
    # H,L,W,N,V,K,T.
    side = [2, -2, 0, -2, 0, 2, 0]
    children = [(0, 3, -1), (3, 5, -1)]
    returns = [(0, 1, 2), (0, 3, 4), (5, 3, 6)]
    extra = [(0, 4, 1, 1), (0, 4, 1, -1)]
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
                    (1, 3, 1), (3, 1, -1), (0, 3, -2), (5, 6, 2),
                    (3, 6, -2), (1, 5, 2), (5, 1, -2), (1, 6, -1)]:
        add(e(i, j, r))
    joint(0, 1, 1)
    joint(0, 1, -1)
    return f


if __name__ == '__main__':
    with gzip.open(HERE / 'ambiguous.json.gz', 'rt') as handle:
        indices, hints = json.load(handle)
    f = problem()
    if not replay([f[i] for i in indices], hints):
        raise ValueError('invalid proof')
    print(len(f), len(indices), len(hints))
