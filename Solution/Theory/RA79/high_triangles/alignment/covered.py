"""Check the possible ordered profiles of a common joint neighbour."""

import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path

from aligned import A, R, bad, checked


profiles = {
    "-++-": "ABCD",
    "-++>": "ABCD",
    "-+<-": "AC",
    "-+<>": "ABC",
    "-<+-": "A",
    "-<+>": "A",
    "-<<-": "A",
    "-<<>": "A",
    "<++-": "AB",
    "<<+-": "AC",
    "<<+>": "A",
}


def problem(options, add):
    # High H, low L, high T, with two mixed returns.
    n = 3
    ends = [2, -2, 2, 0, 0]
    returns = [(0, 1, 3), (2, 1, 4)]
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
    first = returns[:2 + 2 * n]
    extra = [(x, w, d) for h, l, w in first for x in (h, l) for d in R]
    rows = range(v + len(extra))

    def e(i, j, d):
        return 3 + 4 * (i * v + j) + A.index(d)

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

    def joint(i, j, d, *guard):
        for a, b, c in bad:
            if a == d:
                for k in V:
                    add(*guard, -e(j, k, b), -e(i, k, c))
            if b == d:
                for k in rows:
                    add(*guard, -e(k, i, a), -e(k, j, c))

    add(e(0, 1, 1))
    add(e(1, 0, -1))
    for d in R:
        joint(1, 2, d, -d)
        joint(2, 0, d, -2 * d)
    for i, j, d in children.values():
        joint(i, j, d)
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        for i, d, j in product(rows, R, D):
            add(-e(i, w, d), -e(i, j, d), e(j, w, -ends[j]))
        for i, j, d in children.values():
            add(-e(i, w, d), e(j, w, -ends[j]))
    for h, l, w in first:
        for a, b, c in permutations([h, l, w]):
            for i, j, d in product(rows, V, R):
                add(-e(i, a, d), -e(i, c, -d), -e(j, b, -d), -e(j, c, d), e(i, j, d))
    for z, (x, w, d) in enumerate(extra, v):
        for k in V:
            for a, b, c in bad:
                if a == d:
                    add(-e(z, k, b), -e(x, k, c))
                    add(-e(z, k, b), -e(w, k, c))

    # Deny each listed profile and pair of marks.
    pairs = [(0, 2), (2, 0), (1, 2), (2, 1), (0, 3), (1, 3)]
    marks = {"A": "<>", "B": "<+", "C": "->", "D": "-+"}
    labels = {"+": 1, "-": -1, "<": 2, ">": -2}
    for row, letters in profiles.items():
        for letter in letters:
            add(*[-e(i, j, labels[x]) for (i, j), x in zip(pairs, row + marks[letter])])


options = [*range(6), 8, 10, 11, 14, 17]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        indices, lemmas = json.load(handle)
    selected = set(indices)
    formula = []
    count = 0

    def add(*clause):
        global count
        if count in selected:
            formula.append(clause)
        count += 1

    problem(options, add)
    if not all(c and all(type(x) is int and x for x in c) for c in lemmas):
        raise ValueError("Invalid clause")
    if not checked(formula, lemmas):
        raise ValueError("Invalid conflict proof")
    print(count, len(formula), len(lemmas))
