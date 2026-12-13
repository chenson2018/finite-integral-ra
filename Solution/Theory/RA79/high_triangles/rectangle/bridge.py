"""A return middle must separate probes at opposite ends."""

import gzip
import json
import sys
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import A, R, bad, legal, replay

CASES = ("positive", "negative")


def problem(case, indices=None):
    d = 1 if case == "positive" else -1
    # H,L, a return middle, an ordered triangle and two conditional companions.
    side = [2, -2, 0, 2, 2, 2, -2, 0, 2, 0]
    prescribed = [(0, 1, 1), (1, 0, -1), (0, 2, -1), (3, 4, d), (4, 5, d), (3, 5, -d)]
    children = [(0, 1, 1), (1, 0, -1), (0, 6, -1), (1, 8, 1)]
    returns = [(0, 1, 2, 1), (0, 6, 7, -1), (8, 1, 9, -1)]
    pairs = []
    start = 0
    for _ in range(2):
        stop = len(side)
        for i in range(start, stop):
            if not side[i]:
                continue
            for a in R:
                if any(x == i and r == a for x, _, r in children):
                    continue
                j = len(side)
                children.append((i, j, a))
                side.extend([-side[i], 0])
                if side[i] == 2:
                    returns.append((i, j, j + 1, a))
                else:
                    returns.append((j, i, j + 1, -a))
        start = stop
    for h, l, w, r in returns:
        pairs.extend([(h, l, r), (h, w, 2), (w, l, 2)])

    n = len(side)
    V = range(n)
    high = [i for i in V if side[i] == 2]
    low = [i for i in V if side[i] == -2]
    U = range(stop)
    extra = [
        (w, i, a, b)
        for h, l, w, _ in returns
        if w in U
        for i in (h, l)
        for a, b in product(R, repeat=2)
    ]
    rows = range(n + len(extra))

    def cols(i):
        return V if i < n else U

    wanted = None if indices is None else set(indices)
    clauses = []
    count = 0

    def e(i, j, a):
        return 1 + 4 * (n * i + j) + A.index(a)

    def add(*c):
        nonlocal count
        if wanted is None or count in wanted:
            clauses.append(c)
        count += 1

    for i, j, a in prescribed:
        add(e(i, j, a))
    for i, j in ((i, j) for i in rows for j in cols(i)):
        row = [e(i, j, a) for a in A]
        add(*row)
        for u, v in combinations(row, 2):
            add(-u, -v)
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
        if side[j]:
            add(-e(i, j, -side[j]))
        for k in cols(i):
            for a, b, c in bad:
                add(-e(i, j, a), -e(j, k, b), -e(i, k, c))

    for x, y, r in pairs:
        for a, b, c in bad:
            if a == r:
                for k in V:
                    add(-e(y, k, b), -e(x, k, c))
            if b == r:
                for k in rows if x in U and y in U else V:
                    add(-e(k, x, a), -e(k, y, c))

    for h, l, w, _ in returns:
        for i, j, a in product(rows if w in U else V, high + low, R):
            if j not in cols(i):
                continue
            add(-e(i, w, a), -e(i, j, a), e(j, w, -side[j]))
        for i, j, a in children:
            add(-e(i, w, a), e(j, w, -side[j]))
        for x, y, z in permutations((h, l, w)):
            for i, j, r in product(rows if w in U else V, V, R):
                if j not in cols(i):
                    continue
                add(-e(i, x, r), -e(i, z, -r), -e(j, y, -r), -e(j, z, r), e(i, j, r))

    # Common signed neighbours on each joint blue side and witnesses
    # for opposite signs whenever the ordered label permits them.
    for k, (x, y, a, b) in enumerate(extra, n):
        guard = [] if a == b else [e(x, y, d) for d in A if not legal(d, b, a)]
        for i, r in ((x, a), (y, b)):
            for j in U:
                for u, v, c in bad:
                    if u == r:
                        add(*guard, -e(k, j, v), -e(i, j, c))

    for h, l, w in product(high, low, [w for _, _, w, _ in returns]):
        add(-e(h, w, 2), -e(l, w, -2))
    return count, clauses


if __name__ == "__main__":
    with gzip.open(HERE / "bridge.json.gz", "rt") as stream:
        proofs = json.load(stream)
    for case in CASES:
        indices, hints = proofs[case]
        count, clauses = problem(case, indices)
        if not replay(clauses, hints):
            raise ValueError("invalid proof for " + case)
        print(case, count, len(clauses), len(hints))
