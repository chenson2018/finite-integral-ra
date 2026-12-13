"""Exclude the nonreciprocal pentagon and derive the cycle row forms.

Run with python-sat. See README.md for the six exclusions.
"""

from itertools import permutations, product

from pysat.formula import IDPool
from pysat.solvers import Solver


def test(n, cover=()):
    p = IDPool().id
    s = Solver(name="cadical195")
    c = s.add_clause

    # V contains the roots, the moving targets Q, then their samples T.
    V = list(range(n))
    L = {}
    for i, d in product(range(n), (1, 2)):
        L[i, d] = len(V)
        V.append(len(V))

    def r(i, j):
        return p(("r", i, j))

    def e(i, j, d):
        return p(("e", i, j, d))

    def u(i, j, d):
        return p(("u", i, j, d))

    T = {j: len(V) + k for k, j in enumerate(L.values())}
    W = V[:]
    V += list(T.values())
    for i in V:
        c([-r(i, i)])
        if cover:
            c([r(a, i) for a in cover])
        for j in V:
            c([-r(i, j), e(i, j, 1), e(i, j, 2)])
            c([-e(i, j, 1), -e(i, j, 2)])
            need = p(("need", i, j))
            for k in V:
                c([need, r(i, j), r(k, i), -r(k, j)])
            c([-need, u(i, j, 1), u(i, j, 2)])
            for d in (1, 2):
                c([-e(i, j, d), r(i, j)])
                for k in V:
                    c([-u(i, j, d), -e(i, k, d), r(k, j)])
                if (i, d) in L:
                    c([-u(i, j, d), r(L[i, d], j)])

    def joint(i, j, d, C):
        for k in V:
            if C:
                c(C + [-r(i, k), -r(j, k)])
                c(C + [-r(k, i), -r(k, j)])
            else:
                c([-e(i, k, d), -r(j, k)])
                c([-r(i, k), -e(j, k, 3 - d)])
                c([-e(k, i, 3 - d), -r(k, j)])
                c([-r(k, i), -e(k, j, d)])

            p0 = p(("joint", i, j, k, d))
            for z in range(n):
                c(C + [p0, r(i, k), r(j, k), r(z, i), r(z, j), -r(z, k)])
            c([-p0, u(i, k, 3 - d)])
            c([-p0, u(j, k, d)])

    for (i, d), j in L.items():
        joint(i, j, d, [])
        for k in V:
            c([-e(i, k, d), e(i, j, d)])
    for i, j in permutations(V, 2):
        for d in (1, 2):
            joint(i, j, d, [-e(i, j, d)])

    for (x, d), q in L.items():
        t = T[q]

        # Generic ordinary x sees t as d, sees other earlier columns W via x row.
        def at(i, x=x, t=t):
            return p(("mark", x, t, i))

        for k in W:
            for a in (1, 2):
                c([-e(q, k, a), e(t, k, a)])
            c([r(q, k), -r(t, k)])
            c([-r(x, k), -r(k, t), e(x, k, 3 - d)])
            c([-r(x, k), -r(k, t), e(k, t, 3 - d)])
            # if x,k and k,t blue, return t below x must see k red by sign marked.
            for a in (1, 2):
                B = [r(x, k), r(k, t), (-1 if a == 1 else 1) * at(k)]
                c(B + [u(k, t, a)])
                for j in W:
                    c(B + [r(x, j), r(j, t), -e(k, j, a)])
                    c(B + [r(x, j), r(j, t), -e(j, k, 3 - a)])

        # Any joint pair u,v among W seeing red marks forces the same signs
        for (i, b), j in L.items():
            c([r(x, i), r(x, j), r(i, t), r(j, t), (-1 if b == 1 else 1) * at(i)])
            c([r(x, i), r(x, j), r(i, t), r(j, t), (1 if b == 1 else -1) * at(j)])
    return s, r, V


def verify(name, s, assumptions=()):
    if s.solve(assumptions=list(assumptions)) is not False:
        raise ValueError(name)
    print(name, "excluded")


# An induced five-cycle with one nonreciprocal edge. Probe 5 hits 0.
s, r, V = test(6)
for i, j, k in permutations(V, 3):
    s.add_clause([-r(i, j), -r(j, k), -r(k, i)])
for i in range(5):
    j = (i + 1) % 5
    s.add_clause([r(i, j), r(j, i)])
s.add_clause([r(5, 0)])
verify("nonreciprocal pentagon", s, [r(0, 1), -r(1, 0)])

# The missed probe 3 has an incoming hit from 4.
s, r, V = test(5)
for i in range(3):
    s.add_clause([r(i, (i + 1) % 3)])
    s.add_clause([-r(i, 3)])
s.add_clause([r(4, 3)])
verify("cycle misses a column", s)

s, r, V = test(5, range(3))
for i in range(3):
    s.add_clause([r(i, (i + 1) % 3)])
verify("cycle vertex hit, rest of class missed", s, [r(0, 4), -r(3, 4), r(3, 1)])
for i in range(3):
    for j, k in product(V, repeat=2):
        s.add_clause([-r(j, (i + 1) % 3), -r(i, k), r(j, k)])
for x, y in [(2, 3), (3, 2), (4, 0)]:
    verify(
        ("partial hit violates implication", x, y),
        s,
        [r(0, 4), r(3, 4), -r(3, 1), -r(x, y)],
    )
