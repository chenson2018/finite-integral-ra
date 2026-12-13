"""A mark forced by the absence of a triangle on a reciprocal crossing."""
import json
from pathlib import Path
from itertools import combinations, product
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad, checked

options = {
    (1, 1): [3, 5],
    (1, -1): [3, 4],
    (-1, 1): [1, 2, 5, 8, 9, 10, 11],
    (-1, -1): [2, 4],
}


def base(n, ends, returns, companions, clauses=None):
    probes = range(n)
    f = [] if clauses is None else clauses

    def e(i, j, r):
        return 1 + 4*(i*n+j) + A.index(r)

    def add(*c):
        f.append(list(c))

    for i, j in product(probes, repeat=2):
        labels = [e(i, j, r) for r in A]
        add(*labels)
        for a, b in combinations(labels, 2):
            add(-a, -b)
        if j in ends:
            add(-e(i, j, -ends[j]))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
    for i, j, k in product(probes, repeat=3):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))
    for h, l, w, r in returns:
        for i, j, label in ((h, l, r), (h, w, 2), (w, l, 2)):
            if not label:
                continue
            for a, b, c in bad:
                if a == label:
                    for k in probes:
                        add(-e(j, k, b), -e(i, k, c))
                if b == label:
                    for k in probes:
                        add(-e(k, i, a), -e(k, j, c))
        for i, j, a in product(probes, ends, R):
            add(-e(i, w, a), -e(i, j, a), e(j, w, -ends[j]))
        for i, j, a in companions:
            add(-e(i, w, a), e(j, w, -ends[j]))

    def misses(i, j):
        # If a joint contact is prescribed, there is no way to miss.
        if any({h, l} == {i, j} for h, l, _, _ in returns):
            return [[]]
        return [[e(i, j, ends[j])], [e(j, i, ends[i])]]

    return f, e, add, misses


def problem(d, s):
    ends = {0: 2, 1: -2, 2: -2}
    returns = [(0, 1, 3, 1), (0, 2, 4, s)]
    child = {}
    companions = []
    n = 5
    for k in options[d, s]:
        i = k // 2 if k < 6 else child[k // 2 - 3]
        j = child[k] = n
        n += 2
        r = R[k % 2]
        ends[j] = -ends[i]
        companions.append((i, j, r))
        returns.append((i, j, j+1, r) if ends[i] == 2 else (j, i, j+1, -r))
    f, e, add, misses = base(n, ends, returns, companions)
    # Each other end probe lacks a joint contact with at least one of H,L.
    for i in ends:
        if i not in (0, 1):
            for x, y in product(misses(i, 0), misses(i, 1)):
                add(*x, *y)

    add(e(0, 1, 1))
    add(e(1, 0, d))
    add(e(0, 2, s))
    add(e(2, 0, 2))
    add(-e(2, 3, s))
    return f


if __name__ == "__main__":
    proofs = json.loads((HERE / "incident.json").read_text())
    for case, (indices, hints) in zip(options, proofs, strict=True):
        f = problem(*case)
        if not checked([f[i] for i in indices], hints):
            raise ValueError("invalid proof")
        print(*case, len(f), len(indices), len(hints))
