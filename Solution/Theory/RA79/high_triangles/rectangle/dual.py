"""Signed companions and cyclic colours when both ends have silent probes."""

import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad
from threebad import replay


OPTIONS = {
    "both": ([0, 3, 4, 7, 9, 10, 13, 15, 16, 19], [2, 5, 9, 15, 17, 22, 27, 29]),
    "patterns": ([0, 3, 4, 7], [26]),
    "colour": ([7, 8, 9, 10, 11], [24, 26]),
    "directions": ([0, 8, 9, 10, 11], [17, 29]),
    "shared": ([7, 8, 9], [26]),
}

PAIRS = [
    (1, 8), (8, 1), (3, 6), (6, 3), (0, 6), (0, 8),
    (5, 1), (5, 3), (0, 7), (0, 9), (5, 2), (5, 4),
]
PATTERNS = [
    "+-<>+<>->-+<", "<>-+<-+>+><-", "<><><<+--+-+",
    "<><>+-+--+-+", "<><><<>>-+-+", "<><>+->>-+-+",
]


def problem(add, mode):
    opts, witnesses = OPTIONS[mode]
    ends = [2, -2, 0, -2, 0, -2, 2, 0, 2, 0]
    if mode == "both":
        ends += [2] * 3 + [-2] * 3
    if mode in ("colour", "directions"):
        ends += [2, 2]
    if mode == "shared":
        ends += [2]
    returns = [(0, 1, 2), (0, 3, 4), (6, 5, 7), (8, 5, 9)]
    children = [(0, 1, 1), (0, 3, -1), (5, 6, 1), (5, 8, -1)]
    for k in opts:
        i = [1, 3, 6, 8, *range(10, 16)][k // 2]
        j = len(ends)
        children.append((i, j, R[k % 2]))
        ends += [-ends[i], 0]
        h, l = (i, j) if ends[i] == 2 else (j, i)
        returns.append((h, l, j + 1))
    extra = []
    for k in witnesses:
        h, l, w = returns[k // 8]
        extra.append(((h, l)[(k // 4) % 2], w, R[(k // 2) % 2], R[k % 2]))
    v = len(ends)
    V = range(v)
    D = [i for i in V if ends[i]]
    rows = range(v + len(extra))

    def e(i, j, d):
        return 1 + 4 * (i * v + j) + A.index(d)

    for i, j in product(rows, V):
        a = [e(i, j, d) for d in A]
        add(*a)
        for b, c in combinations(a, 2):
            add(-b, -c)
        if ends[j]:
            add(-e(i, j, -ends[j]))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
    for i, j, k in product(rows, V, V):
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

    for j in V:
        if ends[j]:
            add(e(5 if ends[j] == 2 else 0, j, ends[j]))

    if mode == "both":
        for i in (10, 13):
            for j, k in combinations(range(i, i + 3), 2):
                add(e(j, k, 1), e(j, k, -1))
        # Apply the two misses test at each parent.
        for p in (0, 5):
            sign = ends[p]
            add(-e(p + 1, p, sign), -e(p + 3, p, sign))
            for i, r in [(p + 1, 1), (p + 3, -1)]:
                add(-e(i, p, r))
                add(-e(i, p, -r), e(i, i + 1, -sign))
                add(-e(i, p, sign), e(i, i + 1, r))
        add(-e(1, 0, -1), -e(1, 5, -1))
    else:
        for p in (0, 5):
            for i, r in [(p + 1, 1), (p + 3, -1)]:
                add(e(i, 0, -r))
                add(e(i, 5, -r))
                add(e(i, i + 1, -ends[p]))

    if mode == "patterns":
        for code in PATTERNS:
            add(*[-e(i, j, A["+-<>".index(c)]) for (i, j), c in zip(PAIRS, code)])
    if mode == "colour":
        joint(10, 11, 1)
        for x, y in [(1, 2), (2, -1), (-1, 1)]:
            for u, z in product([-2, x] if x != 2 else [-2], [-2, y] if y != 2 else [-2]):
                add(-e(10, 0, x), -e(11, 0, y), -e(10, 5, u), -e(11, 5, z))
    if mode == "directions":
        add(e(10, 0, 1))
        add(e(11, 0, 2), e(11, 0, -1))
        add(-e(11, 0, -1), e(11, 5, -1))
        add(-e(11, 0, -1), e(10, 11, 2))
        add(e(10, 11, 2), e(11, 10, 2))
        add(e(10, 11, 2), e(10, 5, -2))
    if mode == "shared":
        add(e(1, 8, 1))
        add(e(8, 1, -1))
        add(-e(10, 0, 2))
        add(e(10, 5, -2))
    for i, j, d in children:
        joint(i, j, d)
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        for i, d, j in product(rows, R, D):
            add(-e(i, w, d), -e(i, j, d), e(j, w, -ends[j]))
        for i, j, d in children:
            add(-e(i, w, d), e(j, w, -ends[j]))
        for a, b, c in permutations([h, l, w]):
            for i, j, d in product(V, V, R):
                add(-e(i, a, d), -e(i, c, -d), -e(j, b, -d), -e(j, c, d), e(i, j, d))
    for z, (x, y, r, s) in enumerate(extra, v):
        for k in V:
            for a, b, c in bad:
                if a == r:
                    add(-e(z, k, b), -e(x, k, c))
                if a == s:
                    add(-e(z, k, b), -e(y, k, c))

    return 4 * len(rows) * v


def verify(mode, indices, hints):
    selected = set(indices)
    formula = []
    count = 0

    def add(*clause):
        nonlocal count
        if count in selected:
            formula.append(clause)
        count += 1

    bound = problem(add, mode)
    if not all(c and all(type(x) is int and 0 < abs(x) <= bound for x in c) for c in hints):
        raise ValueError("Invalid clause")
    if not replay(formula, hints):
        raise ValueError("Invalid conflict proof")
    print(mode, count, len(formula), len(hints))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with gzip.open(HERE / "dual.json.gz", "rt") as handle:
        proofs = json.load(handle)
    for key in OPTIONS:
        verify(key, *proofs[key])
