"""Ordered signs on induced paths and cycles in the crossing graph."""
import gzip
from itertools import combinations, product
import json
from pathlib import Path

from traces import Selection
from turns import R, replay, sampling


MATRICES = {
    "spider": ("111", "100", "010", "001"),
    "pair": ("1100?", "101?0", "1101?", "101?1"),
    "fork": ("1100", "1010", "1101", "1110"),
    "domino": ("110", "111", "011"),
    "height": ("100", "110", "111"),
    "double": ("111", "011", "101", "110"),
    "both": ("111", "100", "101", "011"),
}


def setup(case):
    if case in MATRICES:
        matrix = MATRICES[case]
        sides = [2] * len(matrix) + [-2] * len(matrix[0])
        incidence = {(i, j) for i, row in enumerate(matrix)
                     for j, bit in enumerate(row, len(matrix)) if bit == "1"}
        facts = [(0, len(matrix), 1)]
    else:
        n = int(case)
        sides = [2 if i % 2 == 0 else -2 for i in range(n)]
        incidence = {(i, i + 1) for i in range(n - 1)}
        if n == 8:
            incidence.add((0, n - 1))
        facts = []
        if n == 7:
            facts.extend([(1, 2, 1), (2, 1, 1)])
        else:
            i = 0 if n == 8 else 3
            for k in (i, i + 2):
                facts.extend([(k, i + 1, 1), (i + 1, k, -1)])
    roots = range(len(sides))
    returns = []
    witnesses = []
    for i, j in sorted(incidence):
        h, l = (i, j) if sides[i] == 2 else (j, i)
        w = len(sides)
        sides.append(0)
        returns.append((h, l, w, 0))
        facts.extend([(h, w, 2), (l, w, -2)])
        for a, b in product(R, R):
            witnesses.extend([(h, w, a, b), (w, l, a, b)])
    for i, j in combinations(roots, 2):
        if sides[i] != sides[j] and (i, j) not in incidence:
            if case in MATRICES and matrix[i][j - len(matrix)] == "?":
                continue
            facts.append((i, j, sides[j]))
            for a, b in product(R, R):
                witnesses.append((i, j, a, b))
    children = []
    for i, d in product(roots, R):
        j = len(sides)
        sides.extend([-sides[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if sides[i] == 2 else (j, i, j + 1, -d))
    return sides, returns, children, witnesses, facts


def problem(case, selected, use=None):
    sides, returns, children, witnesses, facts = setup(case)
    if use is not None:
        witnesses = [witnesses[i] for i in use]
    f, e = sampling(sides, returns, children, witnesses, sink=selected)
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
    inclusions = {
        "height": [(0, 1), (0, 2)],
        "pair": [(0, 2), (1, 3)],
        "fork": [(0, 2), (0, 3), (1, 3)],
    }
    for j, c in enumerate(sides):
        if c != -2:
            continue
        for i, k in inclusions.get(case, ()):
            f.append([e(i, j, -2), -e(k, j, -2)])
        if case == "spider":
            for a, b in combinations((1, 2, 3), 2):
                f.append([-e(j, 0, 2), e(j, a, 2), e(j, b, 2)])
    return f


if __name__ == "__main__":
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        tests = json.load(handle)
    for case in ("7", "8", "9", *MATRICES):
        use, indices, hints = tests[case]
        f = problem(case, Selection(indices), use)
        if not replay([f.kept[i] for i in indices], hints):
            raise ValueError("Invalid proof")
        print(case, len(use), f.count, len(indices), len(hints))
