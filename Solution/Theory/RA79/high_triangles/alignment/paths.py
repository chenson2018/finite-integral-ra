"""Check the path restriction in paths.md using standard Python."""

import json
from itertools import combinations, product
from pathlib import Path

from aligned import A, R, bad, checked


def problem():
    # Four high probes and a low probe. Each mixed contact has a middle.
    H, L = [0, 1, 2, 3], [4]
    returns = [(i, 4, i + 5, None) for i in H]
    options = [0, 1, 2, 4, 6, 7, 8, 10, 11, 14, 15, 30, 32, 33, 34, 35, 36, 37, 38]
    children = []
    index = {}
    witnesses = []
    for u in sorted(options):
        if u >= 30:
            # A common red target of a coupled blue pair.
            h, l, w, _ = returns[(u - 30) // 4]
            i, j = (h, w) if (u - 30) % 4 < 2 else (w, l)
            witnesses.append((i, j, R[u % 2]))
            continue
        i = u // 2 if u < 10 else index[u // 2 - 5]
        d = R[u % 2]
        j = 9 + 2 * len(children)
        index[u] = j
        if i in H:
            L.append(j)
            children.append((i, j, d, -2))
            returns.append((i, j, j + 1, d))
        else:
            H.append(j)
            children.append((i, j, d, 2))
            returns.append((j, i, j + 1, -d))

    V = range(9 + 2 * len(children))
    rows = range(len(V) + len(witnesses))
    f = []

    def add(*clause):
        f.append(list(clause))

    def e(i, j, d):
        return 6 + 4 * (i * len(V) + j) + A.index(d)

    for i, j in product(rows, V):
        row = [e(i, j, d) for d in A]
        add(*row)
        for a, b in combinations(row, 2):
            add(-a, -b)
        if j in H:
            add(-e(i, j, -2))
        if j in L:
            add(-e(i, j, 2))
        if i == j:
            for d in R:
                add(-e(i, j, d))
    for i, j, k in product(rows, V, V):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))

    def joint(i, j, d, *guard):
        # Any probe can go after the pair. Any row can go before it.
        for k in rows:
            for a, b, c in bad:
                if a == d and k in V:
                    add(*guard, -e(j, k, b), -e(i, k, c))
                if b == d:
                    add(*guard, -e(k, i, a), -e(k, j, c))

    for h, l, w, d in returns:
        if d is None:
            # Variable h + 1 selects the sign from h to the low probe 4.
            for r in R:
                joint(h, l, r, -r * (h + 1))
        else:
            joint(h, l, d)
        joint(h, w, 2)
        joint(w, l, 2)
        for i in rows:
            for r in R:
                for k in H:
                    add(-e(i, w, r), -e(i, k, r), e(k, w, -2))
                for k in L:
                    add(-e(i, w, r), -e(i, k, r), e(k, w, 2))
        for i, k, r, side in children:
            add(-e(i, w, r), e(k, w, -side))

    joint(0, 1, 1)
    joint(1, 2, 1)
    for r in R:
        joint(2, 3, r, -r * 5)
    for i, j in product(range(4), repeat=2):
        if abs(i - j) > 1:
            add(e(i, j, 2))

    # x,y are the actual blue pair of the given marginals. Each sends
    # sign d to z. Compare the two ordinary edges to every fixed column.
    for z, (i, j, d) in enumerate(witnesses, len(V)):
        for k in V:
            for a, b, c in bad:
                if a == d:
                    add(-e(z, k, b), -e(i, k, c))
                    add(-e(z, k, b), -e(j, k, c))
    return f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    f = problem()
    indices, lemmas = json.loads(Path(__file__).with_suffix(".json").read_text())
    if not checked([f[i] for i in indices], lemmas):
        raise ValueError("Invalid conflict proof")
    print(len(f), len(indices), len(lemmas))
