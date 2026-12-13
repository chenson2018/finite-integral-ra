"""A second sampling order or a compulsory two-way comparison to the other end."""

from itertools import combinations, product

from pysat.solvers import Solver

A = (1, -1, 2, -2)
R = (1, -1)


def legal(a, b, c):
    if abs(a) == abs(b) == abs(c) == 1:
        return a == b == -c
    if abs(a) == abs(b) == abs(c) == 2:
        return a != b or a == c
    return True


bad = [x for x in product(A, repeat=3) if not legal(*x)]


def test(first):
    H = [0, 1, 2]
    L = []
    children = []
    returns = []

    def extend(i, d):
        j = 3 + 2 * len(returns)
        w = j + 1
        if i in H:
            L.append(j)
            returns.append((i, j, w, d))
        else:
            H.append(j)
            returns.append((j, i, w, -d))
        children.append((i, j, d))
        return j

    # Choose low companions. On queried positions take a nonreciprocal
    # one if available.
    primary = {}
    for i, d in product(range(3), R):
        primary[i, d] = extend(i, d)
    # Two high companions at each primary, then one more generation
    # at both high companions of the negative companion of 1.
    extra = []
    for (i, d), j in primary.items():
        for r in R:
            k = extend(j, r)
            if (i, d) == (1, -1):
                extra.append(k)
    for k in extra:
        for d in R:
            extend(k, d)

    V = range(3 + 2 * len(returns))
    s = Solver(name="glucose42")
    add = s.add_clause

    def e(i, j, d):
        return 1 + 4 * (len(V) * i + j) + A.index(d)

    def gate(i, d):
        return 1 + 4 * len(V) ** 2 + 2 * i + R.index(d)

    # Ordered labels, triangle, and hypothesis on second orderings.
    for i, j in product(V, repeat=2):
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
    for i, j, d in [(0, 1, 1), (1, 2, 1), (0, 2, -1)]:
        add([e(i, j, d)])
    for i, j, k in product(H, repeat=3):
        add([e(i, j, 2), e(j, i, 2), e(i, k, 2), e(j, k, 2)])
        if not first:
            add([e(i, j, 2), e(j, i, 2), e(k, i, 2), e(k, j, 2)])
    for (i, d), j in primary.items():
        add([-gate(i, d), e(i, j, -2), e(j, i, 2)])

    for i, j, k in product(V, repeat=3):
        for a, b, c in bad:
            add([-e(i, j, a), -e(j, k, b), -e(i, k, c)])
    for h, l, w, d in returns:
        for i, j, r in [(h, l, d), (h, w, 2), (w, l, 2)]:
            for k in V:
                for a, b, c in bad:
                    if a == r:
                        add([-e(j, k, b), -e(i, k, c)])
                    if b == r:
                        add([-e(k, i, a), -e(k, j, c)])
        for i in V:
            for r in R:
                for k in H:
                    add([-e(i, w, r), -e(i, k, r), e(k, w, -2)])
                for k in L:
                    add([-e(i, w, r), -e(i, k, r), e(k, w, 2)])
        for i, j, r in children:
            add([-e(i, w, r), e(j, w, -2 if j in H else 2)])

    # Order of positions for gates and clauses is X+, X-, Y+, Y-, Z+, Z-.
    G = [gate(i, d) for i in range(3) for d in R]

    def verify(reverse, tests):
        for test in tests:
            assumptions = [G[i] for i in test]
            if reverse is not None:
                assumptions.append(e(2, 0, reverse))
            if s.solve(assumptions=assumptions) is not False:
                raise ValueError((first, reverse, test))
        print("targets" if first else "both", reverse, len(tests), "excluded")

    verify(1, [(1, 3, 4, 5)])
    if first:
        verify(-1, [(0, 3, 4, 5), (1, 3, 4, 5)])
        verify(2, [(0, 1, 2, 5)])
    else:
        verify(-1, [(3, 4, 5)])
        verify(
            2,
            [(x, 3, y) for x in [0, 1] for y in [2, 4, 5]]
            + [(0, 1, 2, 5), (0, 2, 4, 5), (1, 2, 4, 5)],
        )

        # Additional hypothesis for the last six queries only.
        for i, j, k in product(H, repeat=3):
            add([e(i, j, 2), e(k, i, 2), e(i, k, 2), e(j, k, 2)])
        verify(None, [(0, 1), (0, 3), (1, 2), (1, 3), (1, 5), (0, 4, 5)])
    s.delete()


if __name__ == "__main__":
    for first in [False, True]:
        test(first)
