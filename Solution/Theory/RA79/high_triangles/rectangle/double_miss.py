"""No opposite conditional companions can be missed in both directions."""
import gzip
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import A, R, bad, replay
from aligned import legal


def problem(add, use=None):
    # H, L, W, N, V. Return entries give endpoints, middle, sign.
    ends = [2, -2, 0, -2, 0]
    returns = [(0, 1, 2, 1), (0, 3, 4, -1)]
    children = [(0, 1, 1), (0, 3, -1)]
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
    parents = (1, 3, 5, 7, 9, 11, 13)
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
    selected = list(range(len(tests))) if use is None else use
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
                    (0, 3, -2), (3, 0, 2)]:
        add(e(i, j, d))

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



def verify(use, indices, hints):
    keep = set(indices)
    clauses = []
    count = 0

    def add(*clause):
        nonlocal count
        if count in keep:
            clauses.append(clause)
        count += 1

    problem(add, use)
    if not replay(clauses, hints):
        raise ValueError("Invalid conflict proof")
    print(len(use), count, len(clauses), len(hints))


if __name__ == "__main__":
    with gzip.open(HERE / "double_miss.json.gz", "rt") as handle:
        verify(*json.load(handle))
