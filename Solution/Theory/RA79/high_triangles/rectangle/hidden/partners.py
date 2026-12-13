"""Partners of a joint red pair with both ordered comparisons blue."""

import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "matching"))
from octahedron import A, R, bad, legal, replay


def problem(stage, add):
    # H, L, W, A, B, S, T. Return entries give endpoints, middle, sign.
    ends = [2, -2, 0, -2, 2, 0, 0]
    returns = [(0, 1, 2, 1), (0, 3, 5, None), (4, 1, 6, None)]
    children = []
    risk = {}

    def choose(i, b, d):
        j = len(ends)
        ends.extend([b, 0])
        children.append((i, j, d))
        if i == 2:
            risk[j + 1] = b
        if b == -2:
            returns.append((i, j, j + 1, d))
        else:
            returns.append((j, i, j + 1, -d))

    for b, d in product((2, -2), R):
        choose(2, b, d)
    parents = (0, 1, 3, 4, 7, 9, 11, 13)
    for i, d in product(parents, R):
        choose(i, -ends[i], d)

    # Keep actual choices at the three ordinary samples of H, L, W.
    early = len(ends)
    copies = []
    for i, j, r in children[:8]:
        copies.append((i, j, r, len(ends)))
        ends.extend([ends[j], 0])
    n = len(ends)
    x, y, z = n, n + 1, n + 2
    triple = [(x, y, 1), (x, z, 2), (z, y, 2)]

    tests = []
    for h, l, w, d in returns:
        for k, a, b in product((h, l), R, R):
            tests.append((k, w, a, b))
    for i, j, d in triple:
        for a, b in product(A, A):
            if legal(d, b, a):
                tests.append((i, j, a, b))
    for i, j, r, k in copies:
        for p, a, b in product((x + i, k), R, R):
            tests.append((p, k + 1, a, b))
    selected = TESTS[stage]
    cols = range(n)
    rows = range(n + 3 + len(selected))

    def e(i, j, d):
        return 1 + 4 * (n * i + j) + A.index(d)

    def far(w):
        return 1 + 4 * n * len(rows) + w

    for i, j in product(rows, cols):
        labels = [e(i, j, d) for d in A]
        add(*labels)
        for a, b in combinations(labels, 2):
            add(-a, -b)
        if ends[j]:
            add(-e(i, j, -ends[j]))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
    for w, b in risk.items():
        for i in rows:
            add(-far(w), -e(i, w, -b))

    for i, j, d in [(0, 1, -2), (1, 0, 2), (0, 2, -1), (1, 2, 1),
                    (0, 5, 2), (3, 5, -2), (4, 6, 2), (1, 6, -2)]:
        add(e(i, j, d))
    for i, j in [(0, 3), (3, 0), (4, 1), (1, 4)]:
        add(e(i, j, 1), e(i, j, -1))
    if not stage:
        add(-e(3, 0, 1), -e(4, 1, -1), -e(3, 2, 2), -e(4, 2, -2))
    else:
        add(-e(0, 3, 1), -e(1, 4, -1), -e(2, 0, 1),
            -e(2, 1, -1), -e(1, 5, -1), -e(0, 6, 1))

    def last(i, j, d):
        for a, b, c in bad:
            if a == d:
                for k in cols:
                    add(-e(j, k, b), -e(i, k, c))

    def joint(i, j, d):
        last(i, j, d)
        for a, b, c in bad:
            if b == d:
                for k in rows:
                    add(-e(k, i, a), -e(k, j, c))

    def marks(w):
        for i, j, d in product(rows, cols, R):
            b = ends[j] or risk.get(j)
            if b:
                target = [-far(j)] if j in risk else []
                guard = [far(w)] if risk.get(w) == b else []
                add(-e(i, w, d), -e(i, j, d), e(j, w, -b), *target, *guard)
        for i, j, d in children:
            guard = [far(w)] if risk.get(w) == ends[j] else []
            add(-e(i, w, d), e(j, w, -ends[j]), *guard)

    for h, l, w, d in returns:
        if d is not None:
            joint(h, l, d)
        joint(h, w, 2)
        joint(w, l, 2)
        marks(w)
        if w in risk:
            continue
        for a, b, c in permutations((h, l, w)):
            for i, j, r in product(cols, cols, R):
                add(-e(i, a, r), -e(i, c, -r), -e(j, b, -r), -e(j, c, r), e(i, j, r))
        if stage and d is not None:
            # Stage zero on mixed returns with both ordered entries blue.
            for i, j, s in [(h, l, d), (l, h, -d)]:
                for k in cols:
                    if ends[k] == ends[j]:
                        guard = [-e(i, j, ends[j]), -e(j, i, ends[i]),
                                 e(i, k, ends[k]), e(k, i, ends[i])]
                        add(*guard, e(k, i, s))
                        add(*guard, e(k, w, ends[i]))

    if stage:
        for i, j, d in children:
            if ends[i]:
                for p, k, r in children:
                    if p == i and d == -r:
                        add(-e(i, j, ends[j]), e(i, k, r))

    def inherit(i, p):
        for j, d in product(range(early), A):
            add(-e(p, j, d), e(i, j, d))

    for i in range(3):
        inherit(x + i, i)
    for i, j, d in triple:
        last(i, j, d)
    for i, j, r, k in copies:
        inherit(k, j)
        inherit(k + 1, j + 1)
        add(e(x + i, k, r))
        add(e(x + i, k + 1, -ends[k]))
        joint(k + 1, k, -ends[k])
        marks(k + 1)
    for v, index in enumerate(selected, z + 1):
        i, j, a, b = tests[index]
        last(i, v, a)
        last(j, v, b)
    for i, j, k in product(rows, cols, cols):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))


def verify(stage, proof):
    indices, hints = proof
    keep = set(indices)
    clauses = []
    count = 0

    def add(*c):
        nonlocal count
        if count in keep:
            clauses.append(c)
        count += 1

    problem(stage, add)
    if not replay(clauses, hints):
        raise ValueError("Invalid conflict proof")
    print(stage, count, len(clauses), len(hints))


TESTS = [
    [0, 2, 3, 4, 5, 7, 12, 14, 16, 17, 18, 19, 24, 25, 31, 48, 66, 68, 69, 73, 74, 77,
     97, 101, 106, 107, 110, 197, 200, 201, 202, 212, 216, 217, 221, 256, 258, 282],
    [0, 2, 3, 4, 5, 7, 10, 11, 12, 14, 16, 17, 20, 21, 22, 37, 42, 46, 76, 101, 106,
     122, 161, 162, 165, 181, 197, 201, 202, 212, 216, 217, 235, 236, 245, 246, 249,
     252],
]


if __name__ == "__main__":
    with gzip.open(HERE / "partners.json.gz", "rt") as f:
        first, second = json.load(f)
    verify(0, first)
    verify(1, second)
