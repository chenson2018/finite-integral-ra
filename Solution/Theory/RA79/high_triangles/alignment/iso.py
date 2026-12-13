"""An induced matching of three reciprocal pairs has no isolated pair."""

import gzip
import json
from itertools import combinations, product
from pathlib import Path

from aligned import A, R, bad, checked

CASES = {"positive": (1, 1, 1), "negative": (1, -1, -1), "mixed": (1, 1, -1)}


def problem(case, indices=None):
    signs = CASES[case]
    ends = [2, -2, 0] * 3
    returns = [(i, i + 1, i + 2) for i in (0, 3, 6)]
    children = []
    for i, d in enumerate(signs):
        for j, r in ((3 * i, -d), (3 * i + 1, d)):
            k = len(ends)
            ends.extend([-ends[j], 0])
            children.append((j, k, r))
            h, l = (j, k) if ends[j] == 2 else (k, j)
            returns.append((h, l, k + 1))

    V = range(len(ends))
    roots = (0, 3, 6)
    paths = [(h, k + 1, r) for h, k in product(roots, repeat=2)
             if h != k for r in R]
    rows = range(len(V) + len(paths))
    count = 0
    formula = []
    wanted = None if indices is None else set(indices)

    def e(i, j, d):
        return 1 + 4 * (len(V) * i + j) + A.index(d)

    def add(*clause):
        nonlocal count
        if wanted is None or count in wanted:
            formula.append(clause)
        count += 1

    for i, d in enumerate(signs):
        h = 3 * i
        add(e(h, h + 1, d))
        if i:
            add(e(h + 1, h, -d))
        else:
            add(e(1, 0, 1), e(1, 0, -1))
    for h, k in product(roots, repeat=2):
        if h != k:
            add(e(h, k + 1, -2))
            add(e(k + 1, h, 2))
        if h != k and (k == 0 or (case == "mixed" and h == 0)):
            add(e(h, k, 2))
            add(e(h + 1, k + 1, -2))

    for i, j in product(rows, V):
        a = [e(i, j, d) for d in A]
        add(*a)
        for b, c in combinations(a, 2):
            add(-b, -c)
        if ends[j]:
            add(-e(i, j, -ends[j]))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
        for k in V:
            for a, b, c in bad:
                add(-e(i, j, a), -e(j, k, b), -e(i, k, c))

    def joint(i, j, d):
        for a, b, c in bad:
            if a == d:
                for k in V:
                    add(-e(j, k, b), -e(i, k, c))
            if b == d:
                for k in rows:
                    add(-e(k, i, a), -e(k, j, c))

    for i, j, d in children:
        joint(i, j, d)
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        for i, j, d in product(rows, V, R):
            if ends[j]:
                add(-e(i, w, d), -e(i, j, d), e(j, w, -ends[j]))
        for i, j, d in children:
            add(-e(i, w, d), e(j, w, -ends[j]))
    for x, (h, l, d) in enumerate(paths, len(V)):
        for i, r in ((h, -d), (l, d)):
            for a, b, c in bad:
                if a == r:
                    for j in V:
                        add(-e(i, j, b), -e(x, j, c))
    return count, formula


if __name__ == "__main__":
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        proofs = json.load(handle)
    for case in CASES:
        indices, hints = proofs[case]
        n, f = problem(case, indices)
        if not all(c and all(type(x) is int and x for x in c) for c in hints):
            raise ValueError("Invalid clause")
        if not checked(f, hints):
            raise ValueError("Invalid conflict proof")
        print(case, n, len(f), len(hints))
