"""Finite deductions for the two cyclic palettes of 79_83."""
import json
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad, checked

# Ordinary target codes and conditional companion choices for the witness tests.
options = {
    'source': ([0, 1, 5, 7, 10, 11],
               [(0, 1), (3, 1), (5, -1), (6, -1), (7, 1), (7, -1),
                (11, 1), (13, -1), (16, 1), (16, -1), (17, -1)]),
    'first': ([0, 4, 5, 10],
              [(3, -1), (4, 1), (4, -1), (5, 1), (5, -1),
               (6, 1), (10, 1), (11, -1), (16, 1), (16, -1)]),
    'last': ([0, 7, 11], [(3, 1), (4, -1), (6, -1), (13, -1), (17, 1), (17, -1)]),
}


def problem(test, sign=None):
    witness = test in options
    if witness:
        roots, choices = options[test]
        side = {i: 2 if i < 3 else -2 for i in range(6)}
        for j, k in enumerate(roots, 6):
            side[j] = 2 if k % 4 < 2 else -2
        index = {i: i for i in range(6)}
        index.update({6+k: j for j, k in enumerate(roots, 6)})
    else:
        side = {0: 2, 1: -2, 2: -2, 3: 2}
        if test == 'type':
            side[4] = 2
        choices = list(product(side, R))
        index = {i: i for i in side}

    n = len(side)
    early = list(range(6))
    returns = []
    children = []
    for key, r in choices:
        i, j = index[key], n
        n += 2
        if key < 6:
            early.extend((j, j+1))
        side[j] = -side[i]
        children.append((i, j, r))
        h, l, d = (i, j, r) if side[i] == 2 else (j, i, -r)
        returns.append((h, l, j+1, d))
    probes = range(n)
    rows = range(n+3 if witness else n)
    f = []

    def add(*args):
        f.append(list(args))

    def one(labels):
        add(*labels)
        for x, y in combinations(labels, 2):
            add(-x, -y)

    def e(i, j, d):
        return 1 + 4*(i*n+j) + A.index(d)

    # Colour, outgoing mixed sign, and opposite-end type B.
    def colour(i, k):
        return 1 + 4*n*len(rows) + 6*i + k % 3

    def active(i, r):
        return 1 + 4*n*len(rows) + 6*i + 3 + R.index(r)

    def same(i):
        return 1 + 4*n*len(rows) + 6*i + 5

    # Usual return tests.
    for i, j in product(rows, probes):
        one([e(i, j, d) for d in A])
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
        if j in side:
            add(-e(i, j, -side[j]))
    for i, j, k in product(rows, probes, probes):
        for a, b, d in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, d))
    for h, l, w, r in returns:
        for i, j, d in ((h, l, r), (h, w, 2), (w, l, 2)):
            for a, b, t in bad:
                if a == d:
                    for k in probes:
                        add(-e(j, k, b), -e(i, k, t))
                if b == d:
                    for k in rows:
                        add(-e(k, i, a), -e(k, j, t))
        for x, y, d in product(rows, side, R):
            add(-e(x, w, d), -e(x, y, d), e(y, w, -side[y]))
        for i, j, d in children:
            add(-e(i, w, d), e(j, w, -side[j]))

    # Complete same-end comparisons, activity, and no mixed path.
    for i in side:
        one([colour(i, k) for k in range(3)])
        add(-active(i, 1), -active(i, -1))
    for i, j in product(side, repeat=2):
        if side[i] == side[j]:
            for k, r in product(range(3), (-1, 0, 1)):
                add(-colour(i, k), -colour(j, k+r), e(i, j, r or side[j]))
            for r, s in product(R, repeat=2):
                blue = e(i, j, side[j])
                add(-active(i, r), -active(j, s), blue if r == s else -blue)
        else:
            for r in R:
                add(-e(i, j, r), active(i, r))
                for s in R:
                    add(-e(i, j, r), -active(j, s))
                if test != 'align':
                    for k in range(3):
                        add(-colour(i, k), -e(i, j, r), colour(j, k+r))

    # Compare target colours for signs from one ordinary first sample.
    def targets(i, j, r, s, *guard):
        if r == s:
            add(*guard, e(i, j, side[j]))
        else:
            add(*guard, e(i, j, side[j]), e(i, j, r))

    if not witness:
        for i, j, r in children:
            for x, y, s in children:
                if i == x:
                    targets(j, y, r, s)
            for y in side:
                if side[y] == side[j]:
                    for s in R:
                        targets(j, y, r, s, -e(i, y, s))
        # The two given hits are sampled in opposite directions.
        add(e(0, 1, 1))
        add(e(2, 3, sign))
        add(colour(0, 0))
        add(colour(1, 1))
        if test == 'align':
            for k in range(3):
                add(-colour(2, k), -colour(3, k+sign))
        else:
            pos, neg = [j for i, j, r in children if i == 4]
            # Exclude the aligned colours, and also exclude two hits
            # of the same sign at both conditional companions.
            for k in range(3):
                add(-colour(4, k), -colour(pos, k+1), -colour(neg, k-1))
            for r in R:
                add(-e(4, pos, r), -e(4, neg, r))
        return f

    # From here on the alignment and type tests have been proved.
    for i in side:
        add(-same(i), active(i, 1), active(i, -1))
    for i, j, r in children:
        for k in range(3):
            add(-colour(i, k), same(i), colour(j, k+r))
        for s in R:
            add(-same(i), -active(i, s), e(i, j, s))

    for i in range(6):
        add(colour(i, i))
    a, z, b = n, n+1, n+2
    # a and b agree with the original low 0 and high 1 on early probes.
    for i, j in ((a, 3), (b, 1)):
        for k, d in product(early, A):
            add(-e(j, k, d), e(i, k, d))
        for k, r, v in product(side, R, range(3)):
            base = (-colour(j, v), -e(i, k, r))
            if side[k] == side[j]:
                add(*base, colour(k, v+r))
            else:
                add(*base, same(j), colour(k, v+r))
                for s in R:
                    add(*base, -same(j), -active(j, s), colour(k, v+s))

    for j, k in enumerate(roots, 6):
        add(e(n+k//4, j, R[k % 2]))
    for i, j, k in product((a, z, b), side, side):
        if side[j] == side[k]:
            for r, s in product(R, repeat=2):
                targets(j, k, r, s, -e(i, j, r), -e(i, k, s))
    for i, j, r in ((a, z, 1), (b, z, -1), (a, b, 2)):
        for d, s, t in bad:
            if d == r:
                for k in probes:
                    add(-e(i, k, t), -e(j, k, s))

    for i in side:
        if side[i] == 2:
            add(-active(i, -1), colour(i, 0 if test == 'last' else 2))
        elif test == 'source':
            add(-active(i, 1), -colour(i, 0))
        else:
            add(-active(i, 1), colour(i, 1 if test == 'last' else 0))
    if test == 'first':
        add(-same(3))
    if test == 'last':
        add(same(3))
    return f


cases = [('align', 1), ('align', -1), ('type', 1), ('type', -1),
         ('source', None), ('first', None), ('last', None)]


if __name__ == '__main__':
    proofs = json.loads((HERE / 'palette.json').read_text())
    for test, sign in cases:
        f = problem(test, sign)
        indices, hints = proofs[test+str(sign)]
        if not checked([f[i] for i in indices], hints):
            raise ValueError("invalid proof")
        print(test, sign or '', len(f), len(indices), len(hints))
