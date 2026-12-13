"""Separated negative companions of an unseparated reciprocal pair."""
import gzip
from itertools import product
import json
from pathlib import Path

from turns import A, R, bad, replay, sampling

HERE = Path(__file__).resolve().parent


def problem(side):
    # H,L,W,N,V,J,T,P,S. A separate probe G is used in the end tests.
    ends = [2, -2, 0, -2, 0, 2, 0, 2, 0]
    returns = [(0, 1, 2, 1), (0, 3, 4, -1), (5, 3, 6, 1), (7, 1, 8, -1)]
    children = [(0, 3, -1), (3, 5, -1), (1, 7, 1)]
    ends.append(side)
    choices = [(3, 1), (5, 1), (5, -1), (7, 1), (7, -1)]
    choices.extend([(9, 1), (9, -1)])
    for i, d in choices:
        j = len(ends)
        ends.extend([-ends[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if ends[i] == 2 else (j, i, j + 1, -d))
    witnesses = []
    for h, l, w, _ in returns[:4]:
        for a, b in product(R, R):
            witnesses.extend([(h, w, a, b), (w, l, a, b)])

    # In the matrix test, retain the actual positive high target u at
    # a low sample y from L. Take y with w < y on the W,L side.
    u = len(ends)
    ends.append(2)
    f, e = sampling(ends, returns, children, witnesses, overlap=True, extra=6)
    facts = [(0, 1, 1), (1, 0, -1), (0, 2, -1), (1, 2, -2),
             (0, 3, -1), (1, 3, 1), (3, 1, -1), (5, 6, 2), (3, 6, -2),
             (5, 1, -2), (1, 5, 2)]
    for i, j, d in facts:
        f.append([e(i, j, d)])
    for i in range(len(ends)):
        for l in (1, 3):
            f.append([-e(0, i, 2), -e(l, i, -2)])

    f.append([-e(7, 1, -1), -e(1, 7, -1)])
    f.append([-e(3, 0, 1), -e(3, 5, 1), -e(5, 3, 1)])
    y = len(ends) + len(witnesses)
    w = y + 1
    f.append([e(y, u, 1)])
    for i, j in ((y, 1), (w, 2), (u, 7)):
        for k, d in product(range(u), A):
            f.append([-e(j, k, d), e(i, k, d)])
    for a, b, c in bad:
        if a == 2:
            for k in range(len(ends)):
                f.append([-e(y, k, b), -e(w, k, c)])
    for z, (r, s) in enumerate(product(R, R), w + 1):
        for i, d in ((y, r), (w, s)):
            for a, b, c in bad:
                if a == d:
                    for k in range(len(ends)):
                        f.append([-e(z, k, b), -e(i, k, c)])
    columns = list(product(range(7), repeat=2)) + [(9, j) for j in range(7)]
    return f, [[e(i, j, d) for d in A] for i, j in columns]


def profiles(side, certificate):
    blocks, hints = certificate
    clauses, projection = problem(side)
    results = {}
    for text in blocks:
        if len(text) != len(projection):
            raise ValueError("Wrong projection length")
        indices = ["+-<>".index(c) for c in text]
        clauses.append([-labels[i] for labels, i in zip(projection, indices)])
        row = tuple(A[i] for i in indices)
        results.setdefault(row[:49], set()).add(row[49:])
    if not replay(clauses, hints):
        raise ValueError("Invalid proof of exhaustion")
    print(side, len(clauses) - len(blocks), len(blocks), len(hints))
    return results


def survives(m, ends):
    base = [m[i:i + 7] for i in range(0, 49, 7)]
    types = [2, -2, 0, -2, 0, 2, 0]
    marks = (2, 4, 6)
    pairs = [(i, j, base[i][j]) for i, j in product(range(7), repeat=2)]
    pairs.extend([(0, 2, 2), (2, 1, 2), (0, 4, 2), (4, 3, 2),
                  (5, 6, 2), (6, 3, 2), (5, 3, 1)])

    def allowed(x):
        for i, j, d in pairs:
            if (x[i], d, x[j]) in bad:
                return False
        for i, b in enumerate(types):
            if b and x[i] in R:
                for w in marks:
                    if x[i] == x[w] and base[i][w] != -b:
                        return False
        return True

    options = [A if not b else (*R, b) for b in types]
    rows = {x for x in product(*options) if allowed(x)}
    edge = {(x, d): {y for y in rows if all((d, b, a) not in bad
                                             for a, b in zip(x, y))}
            for x in rows for d in A}

    def supported(x):
        for side, choices in ends.items():
            for d in R:
                if not any(all(x[w] != d or y[w] == -side for w in marks)
                           for y in choices & edge[x, d]):
                    return False
        for j, y in enumerate(base):
            if y not in edge[x, x[j]]:
                return False
        return True

    def witnessed(x, y, d):
        for a, b in product(A, A):
            if (d, b, a) not in bad and edge[x, a].isdisjoint(edge[y, b]):
                return False
        return True

    while True:
        before = len(rows), sum(map(len, edge.values()))
        rows = {x for x in rows if supported(x)}
        for i, j, d in pairs:
            if base[i] not in rows or base[j] not in edge[base[i], d]:
                return False
        for x in rows:
            for d in A:
                edge[x, d] &= rows
                for y in list(edge[x, d]):
                    if not witnessed(x, y, d):
                        edge[x, d].remove(y)
                        edge[y, -d].discard(x)
        if before == (len(rows), sum(map(len, edge.values()))):
            return True


if __name__ == "__main__":
    with gzip.open(HERE / "next.json.gz", "rt") as handle:
        high, low = json.load(handle)
    first = profiles(2, high)
    second = profiles(-2, low)
    matrices = first.keys() & second.keys()
    remaining = sum(survives(m, {2: first[m], -2: second[m]}) for m in matrices)
    print(len(matrices), remaining)
    if remaining:
        raise ValueError("Unresolved matrix")
