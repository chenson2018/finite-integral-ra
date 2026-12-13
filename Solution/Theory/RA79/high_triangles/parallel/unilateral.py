"""One-way ordered crossings out of a fixed end probe have a single sign."""
import gzip
from itertools import product
import json
from pathlib import Path

from turns import A, R, bad, replay, sampling


def problem():
    # H,L,K,N,P,J, then the middles for H,L and K,L and H,N and H,P and J,P.
    ends = [2, -2, 2, -2, -2, 2, 0, 0, 0, 0, 0]
    # Zero in the sign position uses only the coupled blue sides.
    returns = [(0, 1, 6, 1), (2, 1, 7, 0), (0, 3, 8, 0),
               (0, 4, 9, -1), (5, 4, 10, 0)]
    children = [(0, 4, -1)]
    for i, d in [(1, 1), (1, -1), (3, 1), (3, -1),
                 (4, 1), (4, -1), (5, -1)]:
        j = len(ends)
        ends.extend([-ends[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if ends[i] == 2 else (j, i, j + 1, -d))
    witnesses = [
        (6, 1, 1, 1), (6, 1, 1, -1), (0, 6, -1, 1), (0, 6, -1, -1),
        (8, 3, 1, -1), (8, 3, -1, 1), (8, 3, -1, -1), (9, 4, 1, 1),
        (0, 9, 1, -1), (9, 4, 1, -1), (9, 4, -1, 1), (9, 4, -1, -1),
        (11, 12, -1, 1), (11, 12, -1, -1), (13, 14, 1, -1),
        (18, 3, 1, 1), (20, 4, 1, -1), (21, 22, 1, 1), (21, 22, 1, -1),
        (24, 23, 1, 1), (5, 24, -1, 1),
    ]
    f, e = sampling(ends, returns, children, witnesses)
    facts = [(0, 1, 1), (1, 0, 2), (0, 4, -1), (4, 0, 2),
             (2, 7, 2), (1, 7, -2), (0, 8, 2), (3, 8, -2),
             (5, 10, 2), (4, 10, -2)]
    for i, j, d in facts:
        f.append([e(i, j, d)])
    projection = [[e(i, j, d) for d in A] for i, j in product(range(10), repeat=2)]
    return f, projection


def survives(m):
    types = [2, -2, 2, -2, -2, 2, 0, 0, 0, 0]
    marks = range(6, 10)
    base = [m[i:i + 10] for i in range(0, 100, 10)]
    pairs = [(i, j, base[i][j]) for i, j in product(range(10), repeat=2)]
    pairs.extend([(0, 6, 2), (6, 1, 2), (2, 7, 2), (7, 1, 2),
                  (0, 8, 2), (8, 3, 2), (0, 9, 2), (9, 4, 2)])

    rows = {()}
    for i, b in enumerate(types):
        options = A if not b else (*R, b)
        rows = {x + (d,) for x in rows for d in options
                if all((d, base[i][j], a) not in bad and
                       (a, base[j][i], d) not in bad for j, a in enumerate(x))}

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

    rows = {x for x in rows if allowed(x)}
    edge = {(x, d): {y for y in rows if all((d, b, a) not in bad
                                             for a, b in zip(x, y))}
            for x in rows for d in A}

    def supported(x):
        for side in (2, -2):
            for d in R:
                if not any(all(x[w] != d or y[w] == -side for w in marks)
                           for y in rows & edge[x, d]):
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
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        blocks, hints = json.load(handle)
    clauses, projection = problem()
    remaining = 0
    for text in blocks:
        if len(text) != len(projection):
            raise ValueError("Wrong projection length")
        indices = ["+-<>".index(c) for c in text]
        clauses.append([-labels[i] for labels, i in zip(projection, indices)])
        remaining += survives(tuple(A[i] for i in indices))
    if not replay(clauses, hints):
        raise ValueError("Invalid proof of exhaustion")
    print(len(clauses) - len(blocks), len(blocks), len(hints), remaining)
    if remaining:
        raise ValueError("Unresolved matrix")
