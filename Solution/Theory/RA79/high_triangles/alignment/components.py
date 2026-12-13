"""Verify the reciprocal component theorem in components.md."""

import json
from itertools import combinations, product
from pathlib import Path

from aligned import A, R, bad, checked


def problem(add):
    options = [1, 2, 3, 4, 5, 6, 7, 10, 17, 18]
    # H, L, T, U. The first and third probes are high.
    ends = [2, -2, 2, -2]
    n = len(ends)
    returns = [(0, 1, 4), (2, 1, 5)]
    ends.extend([0, 0])
    children = {}
    for u in options:
        i = u // 2 if u < 2 * n else children[u // 2 - n][1]
        j = len(ends)
        children[u] = (i, j, R[u % 2])
        ends += [-ends[i], 0]
        h, l = (i, j) if ends[i] == 2 else (j, i)
        returns.append((h, l, j + 1))

    v = len(ends)
    V = range(v)
    D = [i for i in V if ends[i]]

    def e(i, j, d):
        return 1 + 4 * (i * v + j) + A.index(d)

    for i, j in product(V, V):
        a = [e(i, j, d) for d in A]
        add(*a)
        for b, c in combinations(a, 2):
            add(-b, -c)
        if ends[j]:
            add(-e(i, j, -ends[j]))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
    for i, j, k in product(V, V, V):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))

    def joint(i, j, d):
        for a, b, c in bad:
            if a == d:
                for k in V:
                    add(-e(j, k, b), -e(i, k, c))
            if b == d:
                for k in V:
                    add(-e(k, i, a), -e(k, j, c))

    add(e(0, 1, 1))
    add(-e(1, 0, 2))
    add(-e(2, 1, -2))
    add(-e(1, 2, 2))
    for i, j, d in children.values():
        joint(i, j, d)
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        for i, d, j in product(V, R, D):
            add(-e(i, w, d), -e(i, j, d), e(j, w, -ends[j]))
        for i, j, d in children.values():
            add(-e(i, w, d), e(j, w, -ends[j]))
    # Disallow a joint common neighbour of a reciprocal pair at H or T.
    def contacts(i, k):
        if any({i, k} == {x, y} for x, y, d in children.values()):
            return [[]]
        return [[e(i, k, ends[k])], [e(k, i, ends[i])]]

    for h, l, k in product(D, repeat=3):
        if h in (0, 2) and ends[l] == -2:
            for a, b in product(contacts(h, k), contacts(l, k)):
                add(e(h, l, -2), e(l, h, 2), *a, *b)

    # Forbid all profiles from the theorem, leaving any violation.
    for a, b, c, d in product([1, -1, -2], [1, -1, 2], [1, -1, -2], [1, -1, 2]):
        if ((a in R and c in R and b in R and d in R)
            or (a in R and a == c and b == d == 2)
            or (a == c == -2 and (b == 2 or d == 2 or b == d))):
            add(-e(0, 3, a), -e(3, 0, b), -e(2, 3, c), -e(3, 2, d))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    indices, lemmas = json.loads(Path(__file__).with_suffix(".json").read_text())
    selected = set(indices)
    formula = []
    count = 0

    def add(*clause):
        global count
        if count in selected:
            formula.append(clause)
        count += 1

    problem(add)
    if not all(c and all(type(x) is int and x for x in c) for c in lemmas):
        raise ValueError("Invalid clause")
    if not checked(formula, lemmas):
        raise ValueError("Invalid conflict proof")
    print(count, len(formula), len(lemmas))
