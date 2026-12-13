"""Reciprocal partners forced by two successive one-way mixed hits."""
import gzip
import json
from itertools import combinations, permutations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import A, R, bad, replay


def sampling(side, returns, children, witnesses, overlap=False, extra=0, sink=None):
    n = len(side)
    probes = range(n)
    rows = range(n + len(witnesses) + extra)
    f = [] if sink is None else sink

    def add(*clause):
        f.append(list(clause))

    def e(i, j, d):
        return 1 + 4 * (i * n + j) + A.index(d)

    for i, j in product(rows, probes):
        labels = [e(i, j, d) for d in A]
        add(*labels)
        for a, b in combinations(labels, 2):
            add(-a, -b)
        if side[j]:
            add(-e(i, j, -side[j]))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
    for i, j, k in product(rows, probes, probes):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))

    for h, l, w, d in returns:
        for i, j, s in ((h, l, d), (h, w, 2), (w, l, 2)):
            for a, b, c in bad:
                if a == s:
                    for k in probes:
                        add(-e(j, k, b), -e(i, k, c))
                if b == s:
                    for k in rows:
                        add(-e(k, i, a), -e(k, j, c))
        for i, j, s in product(rows, probes, R):
            if side[j]:
                add(-e(i, w, s), -e(i, j, s), e(j, w, -side[j]))
        for i, j, s in children:
            add(-e(i, w, s), e(j, w, -side[j]))
        if overlap:
            for a, b, c in permutations((h, l, w)):
                for i, j, s in product(probes, probes, R):
                    add(-e(i, a, s), -e(i, c, -s), -e(j, b, -s), -e(j, c, s), e(i, j, s))

    for z, (i, j, u, v) in enumerate(witnesses, n):
        for x, s in ((i, u), (j, v)):
            for a, b, c in bad:
                if a == s:
                    for k in probes:
                        add(-e(x, k, c), -e(z, k, b))

    return f, e


def problem(case):
    # B high, C and A low. B to C is positive, A to B has sign r.
    r = 1 if case == 2 else -1
    side = [2, -2, -2, 0, 0]
    returns = [(0, 1, 3, 1), (0, 2, 4, -r)]
    children = []
    options = [
        [1, 2, 3, 4, 8, 9, 10, 12, 13],
        [1, 2, 3, 9, 10, 11, 12],
        [1, 2, 3, 5, 8, 10, 11, 16],
    ]
    child = {}
    for k in options[case]:
        i = k // 2 if k < 6 else child[(k - 6) // 2]
        j = child[k] = len(side)
        d = R[k % 2]
        side.extend([-side[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if side[i] == 2 else (j, i, j + 1, -d))
    witnesses = [
        [(0, 3, -1, 1), (0, 3, -1, -1), (3, 1, -1, -1), (0, 4, -1, 1), (4, 2, -1, 1)],
        [(0, 3, -1, 1), (0, 3, -1, -1), (0, 4, -1, 1), (4, 2, -1, 1)],
        [(0, 3, -1, 1), (0, 3, -1, -1), (3, 1, 1, -1), (4, 2, 1, -1),
         (4, 2, -1, -1), (0, 6, 1, -1)],
    ][case]
    f, e = sampling(side, returns, children, witnesses, overlap=case == 1)

    def add(*clause):
        f.append(list(clause))

    probes = range(len(side))
    add(e(0, 1, 1))
    add(e(2, 0, r))
    add(e(0, 2, -2))
    add(e(1, 0, 2))
    for i in probes:
        if case == 0 and side[i] == -2:
            add(e(0, i, -2), -e(i, 0, 1))
        if case == 1 and side[i] == -2:
            add(-e(0, i, 1), -e(i, 0, 1))
        if case in (1, 2) and side[i] == 2:
            add(e(1, i, 2), e(i, 1, -2))
        if case == 2 and side[i] == 2:
            add(-e(2, i, -1), -e(i, 2, 1))
    return f


if __name__ == "__main__":
    with gzip.open(HERE / "turns.json.gz", "rt") as handle:
        proofs = json.load(handle)
    for case in range(3):
        clauses = problem(case)
        proof = proofs[case]
        if not replay(clauses, proof):
            raise ValueError("Invalid certificate")
        print(case, len(clauses), len(proof))
