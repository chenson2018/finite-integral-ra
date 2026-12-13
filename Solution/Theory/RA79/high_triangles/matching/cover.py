"""In the equality case the six red supports cover the ordinary points."""

import json
import sys
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad, checked


def build():
    side = [2] * 3 + [-2] * 3 + [0] * 6
    pairs = [(i, j + 3) for i, j in product(range(3), repeat=2) if i != j]
    T = [(h, l, w, 1 if (l - h) % 3 == 1 else -1) for w, (h, l) in enumerate(pairs, 6)]
    children = []
    # Row -1 is ordinary. Choose its high and low targets of both signs.
    for a, d in product([2, -2], R):
        children.append((-1, len(side), d))
        side.append(a)
    # Only the two low targets at the ordinary point need companions.
    for u in range(4, 8):
        j = len(side)
        i = 12 + u // 2
        d = R[u % 2]
        children.append((i, j, d))
        side.extend([-side[i], 0])
        T.append((i, j, j + 1, d) if side[i] == 2 else (j, i, j + 1, -d))
    n = len(side)
    V = range(n)
    rows = range(-1, n)
    f = []

    def add(*c):
        f.append(c)

    def e(i, j, d):
        return 1 + 4 * ((i + 1) * n + j) + A.index(d)

    for i, j in product(rows, V):
        position = [e(i, j, d) for d in A]
        add(*position)
        for a, b in combinations(position, 2):
            add(-a, -b)
        if side[j]:
            add(-e(i, j, -side[j]))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
        for k in V:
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

    for i in range(6):
        joint(i, i - 2 if i % 3 == 2 else i + 1, 1)
        add(e(-1, i, side[i]))
    for i, j, d in children:
        if i == -1:
            add(e(i, j, d))
    for h, l, w, d in T:
        joint(h, l, d)
        joint(h, w, 2)
        joint(w, l, 2)
        for i, j in product(rows, V):
            if side[j]:
                for r in R:
                    add(-e(i, w, r), -e(i, j, r), e(j, w, -side[j]))
        for i, j, r in children:
            add(-e(i, w, r), e(j, w, -side[j]))
    return f


if __name__ == "__main__":
    f = build()
    indices, hints = json.loads((HERE / "cover.json").read_text())
    if not checked([f[i] for i in indices], hints):
        raise ValueError("invalid proof")
    print(len(f), len(indices), len(hints))
