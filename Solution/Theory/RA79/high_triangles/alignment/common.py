"""Check the common-partner exclusion in common.md using standard Python."""

import json
from itertools import combinations, product
from pathlib import Path

from aligned import A, R, bad, checked


def problem(mode, signs, options):
    # Three high probes and a low probe. Each mixed contact has a middle.
    H, L = [0, 1, 2], [3]
    returns = [(i, 3, i + 4, d) for i, d in enumerate(signs)]
    children = []
    index = {}
    witnesses = []
    for u in sorted(options):
        if u >= 24:
            # A common red target of a coupled blue pair.
            h, l, w, _ = returns[(u - 24) // 4]
            i, j = (h, w) if u % 4 < 2 else (w, l)
            witnesses.append((i, j, R[u % 2]))
            continue
        i = u // 2 if u < 8 else index[u // 2 - 4]
        d = R[u % 2]
        j = 7 + 2 * len(children)
        index[u] = j
        if i in H:
            L.append(j)
            children.append((i, j, d, -2))
            returns.append((i, j, j + 1, d))
        else:
            H.append(j)
            children.append((i, j, d, 2))
            returns.append((j, i, j + 1, -d))

    V = range(7 + 2 * len(children))
    rows = range(len(V) + len(witnesses))
    f = []

    def add(*clause):
        f.append(list(clause))

    def e(i, j, d):
        return 1 + 4 * (i * len(V) + j) + A.index(d)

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

    def joint(i, j, d):
        # Any probe can go after the pair. Any row can go before it.
        for k in rows:
            for a, b, c in bad:
                if a == d and k in V:
                    add(-e(j, k, b), -e(i, k, c))
                if b == d:
                    add(-e(k, i, a), -e(k, j, c))

    for h, l, w, d in returns:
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

    for i, j, d in [(0, 1, 1), (1, 2, 1), (0, 2, 1 if mode == "linear" else -1)]:
        joint(i, j, d)

    # x,y are the actual blue pair of the given marginals. Each sends
    # sign d to z. Compare the two ordinary edges to every fixed column.
    for z, (i, j, d) in enumerate(witnesses, len(V)):
        for k in V:
            for a, b, c in bad:
                if a == d:
                    add(-e(z, k, b), -e(i, k, c))
                    add(-e(z, k, b), -e(j, k, c))
    return f


def cases():
    yield "linear", (1, 1, 1), [1, 2, 4, 6]
    yield "cycle", (1, 1, 1), [0, 1, 2, 3, 4, 5, 6]
    yield "cycle", (1, 1, -1), [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 26, 27, 28, 33]
    yield "linear", (1, 1, -1), [1, 2, 3, 4, 6, 7, 13, 16, 28, 32]
    yield "linear", (1, -1, 1), [1, 2, 3, 5, 6, 10, 11, 12, 19, 24, 29, 32]
    yield "linear", (-1, 1, 1), [0, 1, 3, 4, 5, 6, 7, 8, 15, 17, 19, 25, 28, 32]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    hints = json.loads(Path(__file__).with_suffix(".json").read_text())
    for mode, signs, options in cases():
        f = problem(mode, signs, options)
        key = mode + " " + "".join("+" if r > 0 else "-" for r in signs)
        indices, lemmas = hints[key]
        if not checked([f[i] for i in indices], lemmas):
            raise ValueError(f"Invalid conflict proof for {key}")
        print(key, len(f), len(indices), len(lemmas))
