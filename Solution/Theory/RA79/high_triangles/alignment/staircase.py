"""Bound the number of low probes needed to cover separated high probes."""

import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path

from aligned import A, R, bad, checked

CASES = {
    "alternating": ((1, -1, 1), (4, 7, 9, 10), [(0, 7, -1, 1)]),
    "change": ((1, -1, -1), (4, 7, 8, 11), [(0, 7, -1, 1), (3, 7, 1, -1)]),
    "constant": ((1, 1, 1), (2, 5, 6, 9, 10, 11),
                 [(0, 4, -1, -1), (0, 7, -1, 1), (3, 7, -1, -1)]),
}


def problem(case, indices=None):
    return generate(*CASES[case], separated=True, overlap=(case == "constant"), indices=indices)


def generate(signs, options, witnesses, separated, overlap, indices=None):
    ends = [2, -2, 0] * 3
    returns = [(i, i + 1, i + 2) for i in (0, 3, 6)]
    children = []
    for u in options:
        j = 3 * (u // 4) + (u // 2) % 2
        k = len(ends)
        ends.extend([-ends[j], 0])
        children.append((j, k, R[u % 2]))
        h, l = (j, k) if ends[j] == 2 else (k, j)
        returns.append((h, l, k + 1))

    V = range(len(ends))
    roots = (0, 3, 6)
    rows = range(len(V) + len(witnesses))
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
        if separated:
            add(e(h, h + 2, 2))
            add(e(h + 1, h + 2, -2))
        else:
            add(e(h + 1, h, 1), e(h + 1, h, -1))
    for h, k in product(roots, repeat=2):
        if h != k:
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

    for h, k in combinations(roots, 2):
        if separated:
            joint(h, k + 1, -2)
        else:
            add(e(k, h + 1, -2))
            add(e(k + 1, h, 2))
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
        if overlap:
            for a, b, c in permutations((h, l, w)):
                for i, j, d in product(V, V, R):
                    add(-e(i, a, d), -e(i, c, -d), -e(j, b, -d), -e(j, c, d), e(i, j, d))
    for x, (h, l, u, v) in enumerate(witnesses, len(V)):
        for i, r in ((h, u), (l, v)):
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
