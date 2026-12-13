"""A silent ordered triangle determines all high rows."""

from itertools import product, combinations
from pathlib import Path
import json
from aligned import A, R, bad, checked


def clauses():
    high = list(range(4))
    low = []
    returns = []
    children = []

    def child(i, d):
        j = 4 + 2 * len(returns)
        (low if i in high else high).append(j)
        side = -2 if i in high else 2
        children.append((i, j, d, side))
        returns.append((i, j, j + 1, d) if side == -2 else (j, i, j + 1, -d))
        return j

    child(0, -1)
    root = child(1, 1)
    child(1, -1)
    child(2, 1)
    child(2, -1)
    child(3, 1)
    child(root, 1)
    V = range(4 + 2 * len(returns))
    F = []

    def e(i, j, d):
        return 4 * (len(V) * i + j) + A.index(d) + 1

    def add(*c):
        F.append(c)

    for i, j in product(V, repeat=2):
        add(*(e(i, j, d) for d in A))
        for a, b in combinations(A, 2):
            add(-e(i, j, a), -e(i, j, b))
        if i == j:
            for d in R:
                add(-e(i, j, d))
        if j in high:
            add(-e(i, j, -2))
        if j in low:
            add(-e(i, j, 2))
        if i < 3 and j < 3:
            add(e(i, j, (j - i + 1) % 3 - 1 or 2))
        if i < 3 and j in low:
            add(e(i, j, -2))
        for k in V:
            for a, b, c in bad:
                add(-e(i, j, a), -e(j, k, b), -e(i, k, c))
    for h, l, w, d in returns:
        for i, j, r in ((h, l, d), (h, w, 2), (w, l, 2)):
            for k in V:
                for a, b, c in bad:
                    if a == r:
                        add(-e(j, k, b), -e(i, k, c))
                    if b == r:
                        add(-e(k, i, a), -e(k, j, c))
        for i in V:
            for a in R:
                for k in high + low:
                    add(-e(i, w, a), -e(i, k, a), e(k, w, -2 if k in high else 2))
        for i, j, a, side in children:
            add(-e(i, w, a), e(j, w, -side))
    add(e(0, 3, 1))
    add(-e(3, 0, -1), -e(3, 2, 1))
    return F


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    f = clauses()
    proof = json.loads(Path(__file__).with_name("spread.json").read_text())
    assert checked(f, proof)
    print(len(f), len(proof))
