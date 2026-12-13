"""Obstructions to long induced paths from a leaf."""
import gzip
from itertools import combinations, product
import json
from pathlib import Path

from traces import Selection
from turns import R, bad, replay, sampling


def setup(n):
    roots = range(n)
    sides = [2 if i % 2 == 0 else -2 for i in roots]
    returns = []
    witnesses = []
    facts = [(1, 2, 1), (2, 1, -1), (2, 3, 1), (3, 2, -1)]
    for i in range(n - 1):
        h, l = (i, i + 1) if sides[i] == 2 else (i + 1, i)
        w = len(sides)
        sides.append(0)
        returns.append((h, l, w, 0))
        facts.extend([(h, w, 2), (l, w, -2)])
        for a, b in product(R, R):
            witnesses.extend([(h, w, a, b), (w, l, a, b)])
    for i, j in combinations(roots, 2):
        if sides[i] != sides[j] and j > i + 1:
            facts.append((i, j, sides[j]))
            for a, b in product(R, R):
                witnesses.append((i, j, a, b))
    children = []
    for i, d in product(roots, R):
        j = len(sides)
        sides.extend([-sides[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if sides[i] == 2 else (j, i, j + 1, -d))
    if n == 10:
        base = len(sides)
        sides.extend([2, 2, -2, -2] * 2)
        for i, d in product((base + 6, base + 7), R):
            j = len(sides)
            sides.extend([-sides[i], 0])
            children.append((i, j, d))
            returns.append((i, j, j + 1, d) if sides[i] == 2 else (j, i, j + 1, -d))
    return sides, returns, children, witnesses, facts


def problem(n, selected, use=None):
    sides, returns, children, witnesses, facts = setup(n)
    if use is not None:
        witnesses = [witnesses[i] for i in use]
    f, e = sampling(sides, returns, children, witnesses, sink=selected,
                    extra=2 if n == 10 else 0)
    if n == 10:
        # Two distinct generic samples from root 4. Their rows agree
        # with that of 4 on the initial probes only.
        base = 6 * n - 1
        u = len(sides) + len(witnesses)
        v = u + 1
        for i, d in ((u, -1), (u, -2), (v, 1), (v, 2)):
            for k in range(base):
                for a, b, c in bad:
                    if a == d:
                        f.append([-e(i, k, b), -e(4, k, c)])
        for j in range(8):
            f.append([e(u + j // 4, base + j, R[j % 2])])
        # The common chord from u to v has label < or -.
        blue = e(v + 1, 0, 1)
        for k in range(len(sides)):
            for a, b, c in bad:
                if a in (2, -1):
                    f.append([-blue if a == 2 else blue, -e(v, k, b), -e(u, k, c)])
    for i, j, d in facts:
        f.append([e(i, j, d)])
    for i, b in enumerate(sides):
        if b:
            for j, c in enumerate(sides):
                if c == -b:
                    f.append([-e(i, j, c), e(j, i, b)])
    for i, j, d in children:
        f.append([-e(i, j, sides[j])])
        for k in (i, j):
            f.append([-e(i, j, -d), e(k, j + 1, sides[k])])
    leaves = [(0, 1, 2)]
    if n in (9, 10):
        leaves.append((n - 1, n - 2, n - 3))
    for x, y, z in leaves:
        f.append([e(x, z, sides[z])])
        f.append([e(z, x, sides[x])])
        for i, j, d in children:
            if i == x:
                for k, b in enumerate(sides):
                    if b == sides[x]:
                        f.append([-e(k, y, -b), e(k, j, -b)])
                        f.append([e(k, y, -b), -e(k, j, -b)])
    return f


if __name__ == "__main__":
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        tests = json.load(handle)
    for n in (9, 10, 11):
        use, indices, hints = tests[str(n)]
        f = problem(n, Selection(indices), use)
        if not replay([f.kept[i] for i in indices], hints):
            raise ValueError("Invalid proof")
        print(n, len(use), f.count, len(indices), len(hints))
