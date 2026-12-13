"""Check the reciprocal comparison alternatives of double.md."""

from itertools import combinations, product
from pysat.solvers import Solver
from forced import A, R, bad


def test(q):
    H = [0, 1, 2]
    L = [3, 4, 5]
    returns = []
    children = []
    for i, r in product(range(6), R):
        j = 6 + 2 * len(returns)
        children.append((i, j, r))
        if i < 3:
            L.append(j)
            returns.append((i, j, j + 1, r))
        else:
            H.append(j)
            returns.append((j, i, j + 1, -r))
    witnesses = [
        (i, j, r) for h, l, w, d in returns for i, j in [(h, w), (w, l)] for r in R
    ]
    V = range(6 + 2 * len(returns))
    rows = range(len(V) + len(witnesses))

    s = Solver(name="cadical195")
    add = s.add_clause

    def e(i, j, d):
        return 1 + 4 * (len(V) * i + j) + A.index(d)

    for i, j in product(rows, V):
        row = [e(i, j, d) for d in A]
        add(row)
        for a, b in combinations(row, 2):
            add([-a, -b])
        if j in H:
            add([-e(i, j, -2)])
        if j in L:
            add([-e(i, j, 2)])
        if i == j:
            for d in R:
                add([-e(i, i, d)])
    for i, d in [(0, 1), (3, q)]:
        add([e(i, i + 1, d)])
        add([e(i + 1, i + 2, d)])
        add([e(i, i + 2, -d)])
    for i, j, k in product(H, repeat=3):
        if i >= 3 and j >= 3:
            continue
        add([e(i, j, 2), e(j, i, 2), e(i, k, 2), e(j, k, 2)])
    for i, j in product(range(3), range(3, 6)):
        add([e(i, j, -2), e(j, i, 2)])

    for i, j, k in product(rows, V, V):
        for a, b, c in bad:
            add([-e(i, j, a), -e(j, k, b), -e(i, k, c)])
    for h, l, w, d in returns:
        for i, j, r in [(h, l, d), (h, w, 2), (w, l, 2)]:
            for k in rows:
                for a, b, c in bad:
                    if k in V and a == r:
                        add([-e(j, k, b), -e(i, k, c)])
                    if b == r:
                        add([-e(k, i, a), -e(k, j, c)])
        for i, r in product(rows, R):
            for k in H:
                add([-e(i, w, r), -e(i, k, r), e(k, w, -2)])
            for k in L:
                add([-e(i, w, r), -e(i, k, r), e(k, w, 2)])
        for i, j, r in children:
            add([-e(i, w, r), e(j, w, -2 if j in H else 2)])
    for y, (i, j, r) in enumerate(witnesses, len(V)):
        for k in V:
            for a, b, c in bad:
                if a == r:
                    add([-e(y, k, b), -e(i, k, c)])
                    add([-e(y, k, b), -e(j, k, c)])

    for p, u in combinations([(4, 3), (5, 4), (5, 3)], 2):
        if s.solve(assumptions=[e(*p, -2), e(*u, -2)]) is not False:
            raise ValueError((q, p, u))
        print(q, p, u, "excluded", flush=True)
    s.delete()


if __name__ == "__main__":
    for q in R:
        test(q)
