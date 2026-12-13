"""Moving from a red return mark to a separated pair."""
import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import A, R, bad, replay


COLUMN = ('cover', 'hits', 'separate', 'table')


def problem(mode):
    # Probe 0 is H and 1 is L. Every new companion is followed by
    # the middle of its own return at the opposite end.
    side = [2, -2, 0]
    returns = [(0, 1, 2)]
    children = []
    choices = [(0, -1), (1, 1)]
    extra = [(0, 2, -1, -1), (0, 2, -1, 1), (1, 2, 1, -1)]
    if mode == 'transfer':
        choices += [(3, 1), (3, -1), (9, 1), (9, -1)]
        extra = [
            (1, 6, 1, 1), (1, 6, -1, -1),
            (0, 2, -1, 1), (1, 2, 1, -1),
            (0, 4, 1, -1), (3, 4, 1, -1), (3, 4, -1, 1), (1, 6, 1, -1),
        ]
    if mode in COLUMN:
        choices += [(3, -1), (7, -1), (9, 1), (9, -1)]
        extra = [
            (0, 2, -1, 1),
            (0, 4, 1, 1), (0, 4, 1, -1), (0, 4, -1, -1),
            (3, 4, -1, 1), (3, 4, -1, -1),
            (5, 6, -1, -1), (1, 6, 1, 1), (1, 6, 1, -1), (1, 6, -1, 1),
        ]
    for i, r in choices:
        if mode in COLUMN and len(side) == 9:
            side.append(2)  # arbitrary high probe G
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
        if mode != 'marks':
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
    for w in probes:
        add(-e(0, w, 2), -e(3 if mode == 'transfer' else 1, w, -2))
    if mode in COLUMN:
        add(e(0, 3, -2))
    if mode == 'marks':
        add(-e(1, 2, -2), -e(1, 3, 1), -e(3, 1, -1))
    elif mode == 'transfer':
        add(-e(1, 3, 1), -e(3, 1, -1),
            -e(9, 10, 2), -e(3, 10, -2), -e(9, 1, -2), -e(1, 9, 2))
    elif mode == 'cover':
        add(e(9, 0, 2))
        add(-e(1, 9, -1))
    elif mode == 'hits':
        add(-e(0, 9, 2), e(9, 0, 1))
        add(e(0, 9, 2), -e(9, 0, 1))
    elif mode == 'separate':
        add(e(9, 0, -1), e(9, 8, 2))
        add(-e(9, 0, -1), -e(9, 8, 2))
    elif mode == 'table':
        add(-e(3, 0, 2), -e(0, 4, 1), -e(3, 4, -1), -e(1, 4, 2),
            -e(0, 8, 1), -e(7, 0, -1), -e(0, 7, 2), -e(1, 8, 2),
            -e(3, 8, -2), -e(7, 8, 2))
    else:
        raise ValueError(mode)
    return f


if __name__ == '__main__':
    with gzip.open(HERE / 'transfer.json.gz', 'rt') as handle:
        proofs = json.load(handle)
    for mode in ('marks', 'transfer', *COLUMN):
        f = problem(mode)
        indices, hints = proofs[mode]
        if not replay([f[i] for i in indices], hints):
            raise ValueError('invalid proof')
        print(mode, len(f), len(indices), len(hints))
