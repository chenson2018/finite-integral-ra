# Released under Apache 2.0 license as described in the file LICENSE.
"""Checks the 6-column case under absence of arbitrarily long unsigned
alternation in signed red neighborhoods. Python 3 standard library only."""

from collections import Counter
from functools import lru_cache
from itertools import product

I = range(6)
T = range(3)
D = range(1, 5)


def allowed(a, b, c):
    if max(a, b, c) <= 2:
        return a == b != c
    if min(a, b, c) >= 3:
        return a != b or c == a
    return True


REQ = {d: [(a, b) for a, b in product(D, repeat=2) if allowed(d, b, a)] for d in D}


def row(i, shift, sign):
    q = (i // 2 + shift) % 3
    a = i % 2 ^ sign
    return 2 * q + a, 2 * q + 1 - a


def aligned():
    for k, h, m0, m1, m2, l0, l1, l2 in product([1, -1], *([[0, 1]] * 7)):
        m = [m0, m1, m2]
        l = [l0, l1, l2]
        yield [(row(i, 1, h if i >= 4 else 0), row(i, 0, 0)) for i in I] + [
            (row(i, 0, m[i // 2]), row(i, k, l[i // 2])) for i in I
        ]


@lru_cache(None)
def ok(x, y):
    return x[0] != y[0] and x[1] != y[1] and x[0] != y[1]


def red(x, y):
    return ok(x[0], y[0]) and ok(x[1], y[1])


def fits(x, G):
    return all(
        red(x, G[k * 6 + i]) and red(G[k * 6 + j], x) for k, (i, j) in enumerate(x)
    )


def label(r, j):
    u, v = r[j // 6]
    return 1 if j % 6 == u else 2 if j % 6 == v else 3 + j // 6


def returns(G, t):
    def domains(side):
        S = range(side * 6, side * 6 + 6)
        return [
            [1, 2]
            if 2 * t not in G[i][0] and 2 * t not in G[i][1]
            else [4]
            if 2 * t in G[i][0]
            else [3]
            for i in S
        ]

    for a in product(*(domains(0) + domains(1))):
        if a[:6].count(1) != 1 or a[6:].count(1) != 1:
            continue
        if all(
            allowed(label(x, j), b, a[i])
            for j, b in enumerate(a)
            for i, x in enumerate(G)
        ):
            yield a


def maps():
    yield [1, 1, 2, 2, 0, 0]
    yield [2, 2, 0, 0, 1, 1]
    for a, b, c in product([0, 1], repeat=3):
        yield [1 + a, 2 - a, 2 * b, 2 - 2 * b, c, 1 - c]


def bymat(Q, sw):
    return [
        (2 * q + (Q[:i].count(q) ^ sw[q]), 2 * q + 1 - (Q[:i].count(q) ^ sw[q]))
        for i, q in enumerate(Q)
    ]


BITS = list(product([0, 1], repeat=3))


def verify_split():
    P = [1, 2, 0, 2, 0, 1]
    for Q in maps():
        for p, q, m in product(BITS, repeat=3):
            G = [(r, row(i, 0, 0)) for i, r in enumerate(bymat(P, p))] + [
                (row(i, 0, m[i // 2]), r) for i, r in enumerate(bymat(Q, q))
            ]
            assert any(not list(returns(G, t)) for t in T)


def domain(x, h, l, a):
    return tuple(
        d
        for d in D
        if (d != 3 or l in x[1])
        and (d != 4 or h in x[0])
        and all(
            allowed(label(x, j), b, d)
            and (x[j // 6] != (j % 6, j % 6) or allowed(2, b, d))
            for j, b in enumerate(a)
        )
    )


def ordinary(G, A):
    X = [x for x in product(product(I, repeat=2), repeat=2) if fits(x, G)]
    # Do not assume ordinary targets are distinct. A tied target can be
    # sampled with either sign, preserving a by the two saturated red slots.
    for t, u, v in product(T, [0, 1], [0, 1]):
        h, l = 2 * t + u, 2 * t + v
        X = [x for x in X if any(domain(x, h, l, a) for a in A[t])]
    assert all(all(i != j for i, j in x) for x in X)
    E = {
        (i, j, d)
        for i, x in enumerate(X)
        for j, y in enumerate(X)
        for d in D
        if (d != 1 or red(x, y)) and (d != 2 or red(y, x))
    }
    for t, u, v in product(T, [0, 1], [0, 1]):
        h, l = 2 * t + u, 2 * t + v
        M = [[domain(x, h, l, a) for x in X] for a in A[t]]
        E = {
            (i, j, d)
            for i, j, d in E
            if any(allowed(d, b, a) for f in M for a in f[i] for b in f[j])
        }
    F = {
        (i, j, d)
        for i, j, d in E
        if all(
            any((i, k, a) in E and (j, k, b) in E for k in range(len(X)))
            for a, b in REQ[d]
        )
    }
    for i, x in enumerate(X):
        if x[0][0] // 2 != x[0][1] // 2:
            assert any(not any((i, j, d) in F for j in range(len(X))) for d in D)
    return len(X)


if __name__ == "__main__":
    verify_split()
    counts = Counter()
    for G in aligned():
        A = [list(returns(G, t)) for t in T]
        if all(A):
            counts[ordinary(G, A)] += 1
    print(counts)
