"""Necessary ordered comparisons on three high probes of different cyclic colours."""
from itertools import product
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'parallel'))
from turns import R, bad, replay, sampling

cases = {
    'from': [(0, 1, 2), (1, 1, 2), (1, -1, 2), (1, -1, -2),
             (2, 1, 2), (2, 1, -2), (2, -1, 2)],
    'to': [(0, 1, 2), (0, -1, 2), (0, -1, -2), (1, 1, 2),
           (1, -1, 2), (1, -1, -2), (2, -1, 2)],
    'fork': [(0, -1, -2), (1, 1, 2), (1, -1, 2), (2, 1, 2), (2, -1, 2)],
    'path': [(0, 1, -2), (0, -1, -2), (1, 1, 2), (1, -1, 2), (2, 1, 2), (2, -1, 2)],
}


extra = {
    'from': [(6, 1, 2), (9, 1, 2), (11, 1, -2), (11, -1, -2), (1, 1, -2), (2, -1, -2)],
    'to': [(7, -1, -2), (9, -1, 2), (11, -1, -2), (0, 1, -2), (2, 1, -2)],
}


def problem(case):
    side = [2, 2, 2]
    colours = {i: i for i in range(3)}
    mixed, children, same = [], [], []

    def after(i, d, b):
        j = len(side)
        side.append(b)
        children.append((i, j, d))
        if b == side[i]:
            colours[j] = (colours[i] + d) % 3
            same.append((i, j, d))
        else:
            mixed.append((i, j, j+1, d) if b == -2 else (j, i, j+1, -d))
            side.append(0)

    for args in cases[case] + extra.get(case, []):
        after(*args)
    f, e = sampling(side, mixed, children, [], overlap=True)
    if case in ('from', 'to'):
        ordered = [(0, 1, 2), (1, 0, 2), (2, 1, 2)]
        ordered.append((0, 2, -1) if case == 'from' else (2, 0, 1))
    elif case == 'fork':
        ordered = [(0, 1, 1), (0, 2, -1), (1, 0, 2), (2, 0, 2)]
        same.append((1, 2, 1))
    elif case == 'path':
        ordered = [(i, j, 2) for i, j in product(range(3), repeat=2) if i != j]
        same.extend([(0, 1, 1), (1, 2, 1)])
    for i, j, d in ordered:
        f.append([e(i, j, d)])
    for i, j, d in same:
        for k in range(len(side)):
            for a, b, c in bad:
                if d == a:
                    f.append([-e(j, k, b), -e(i, k, c)])
                if d == b:
                    f.append([-e(k, i, a), -e(k, j, c)])
    for i, j, d in product(colours, colours, R):
        if (colours[i] + d) % 3 != colours[j]:
            f.append([-e(i, j, d)])
    high = [i for i, b in enumerate(side) if b == 2]

    def colour(i, x):
        return 4 * len(side)**2 + 1 + 3 * i + x % 3

    for i in high:
        f.append([colour(i, x) for x in range(3)])
        for x in range(3):
            f.append([-colour(i, x), -colour(i, x+1)])
        if i in colours:
            f.append([colour(i, colours[i])])
    for i, j, d, x in product(high, high, R, range(3)):
        f.append([-e(i, j, d), -colour(i, x), colour(j, x+d)])
    return f


if __name__ == '__main__':
    with gzip.open(HERE / 'triples.json.gz', 'rt') as handle:
        proofs = json.load(handle)
    for case in cases:
        f = problem(case)
        indices, hints = proofs[case]
        if not replay([f[i] for i in indices], hints):
            raise ValueError('invalid proof')
        print(case, len(f), len(indices), len(hints))
