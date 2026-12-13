# Released under Apache 2.0 license as described in the file LICENSE.
"""One-sided six-high-column obstruction. Standalone Python 3, assertions enabled."""

from collections import Counter
from functools import lru_cache
from itertools import product

I = range(6)
T = range(3)
D = range(1, 5)


def triangle(c, b, a):
    if max(a, b, c) <= 2:
        return c == b != a
    if min(a, b, c) >= 3:
        return c != b or c == a
    return True


requests = {
    c: [(a, b) for a, b in product(D, repeat=2) if triangle(c, b, a)] for c in D
}


def signrow(u, v, blue=3):
    return tuple(1 if i == u else 2 if i == v else blue for i in I)


def diagonals():
    for Q in ([1, 2, 0, 2, 0, 1], [1, 1, 2, 2, 0, 0]):
        for orientation in product([0, 1], repeat=3):
            G = []
            for i, t in enumerate(Q):
                b = Q[:i].count(t) ^ orientation[t]
                G.append(signrow(2 * t + b, 2 * t + 1 - b))
            yield G


def edge(x, y, c):
    return all(triangle(c, b, a) for a, b in zip(x, y))


def fits(x, G):
    return all(edge(x, g, x[j]) for j, g in enumerate(G))


def lows(G, t):
    for b, c in product([0, 1], repeat=2):
        col = signrow(2 * t + b, 2 * t + 1 - b, 4)
        low = signrow(2 * t + c, 2 * t + 1 - c) + (4,)
        J = [x + (r,) for x, r in zip(G, col)] + [low]
        if all(fits(x, J) for x in J):
            yield J


def returns(J, h, d):
    # The first six labels are fixed except the order of the two red signs.
    opts = [[4] if x[h] < 3 else [3] if x[6] < 3 else [1, 2] for x in J[:6]]
    for a in product(*opts):
        if a.count(1) != 1:
            continue
        for e in D:
            K = [x + (r,) for x, r in zip(J, a + (e,))]
            if all(valid(x, K, h, d) for x in K):
                yield K


def valid(x, K, h, d):
    return (
        (x[7] != 3 or x[6] < 3)
        and (x[7] != 4 or x[h] < 3)
        # x to H, H to L, x to L, respectively.
        and triangle(x[h], d, x[6])
        and fits(x, K)
    )


@lru_cache(None)
def labels(x, y):
    return tuple(c for c in D if edge(x, y, c))


def prune(V, generic, directions, extra=lambda x, y, c: True):
    """Saturate a finite set of rows with specified generic witnesses.

    A[i][c] is the bitset of targets of label c from row i. Every row
    must see each generic row in its specified direction. All ordinary
    edges must also have a witness for each legal product.
    """
    if any(g not in V for g in generic):
        return set()
    pos = [V.index(g) for g in generic]
    A = [[0] * 5 for x in V]
    for i, x in enumerate(V):
        for j, y in enumerate(V):
            for c in directions(x, y):
                if extra(x, y, c):
                    A[i][c] |= 1 << j
    while True:
        live = sum(
            1 << i
            for i, x in enumerate(V)
            if all(A[i][x[j]] >> k & 1 for j, k in enumerate(pos))
        )
        if any(not (live >> i & 1) for i in pos):
            return set()
        change = False
        for i in range(len(V)):
            for c in D:
                keep = A[i][c] & live if live >> i & 1 else 0
                scan = keep
                while scan:
                    bit = scan & -scan
                    scan -= bit
                    j = bit.bit_length() - 1
                    for a, b in requests[c]:
                        if not (A[i][a] & A[j][b]):
                            keep -= bit
                            break
                if keep != A[i][c]:
                    A[i][c] = keep
                    change = True
        if not change:
            return {
                (x, y, c)
                for i, x in enumerate(V)
                for j, y in enumerate(V)
                for c in D
                if A[i][c] >> j & 1
            }


def project(F, n=6):
    return {(x[:n], y[:n], c) for x, y, c in F}


def decorated_edges(G, Y, t):
    out = set()
    for J in lows(G, t):
        Z = [x + (a,) for x in Y for a in (1, 2, 4) if fits(x + (a,), J)]
        E = None
        for h in (2 * t, 2 * t + 1):
            for d in sorted({J[h][6], 3 - J[6][h]}):
                keep = set()
                for K in returns(J, h, d):
                    V = [x + (a,) for x in Z for a in D if valid(x + (a,), K, h, d)]

                    def compatible(x, y, c, E=E):
                        return E is None or (x[:7], y[:7], c) in E

                    keep.update(project(prune(V, K, labels, compatible), 7))
                E = keep
        out |= E
    return out


def ordinary(O):
    # Every low group must exist. Each endpoint can also request a low
    # probe of either sign, with its group and other labels unrestricted.
    E = set.intersection(*(project(F) for F in O))
    for d in (1, 2):
        E &= project((x, y, c) for F in O for x, y, c in F if x[6] == d)
        E &= project((x, y, c) for F in O for x, y, c in F if y[6] == d)
    return E


def anchor(G, E, p):
    # Decorate each row y with the label from a fixed point of row p.
    # The unique 0 state is that point itself. Each generic high sample
    # is distinct from it and has the corresponding label in p.
    V = [y + (d,) for x, y, d in E if x == p] + [p + (0,)]
    generic = [g + (p[i],) for i, g in enumerate(G)]

    def directions(x, y):
        d, e = x[6], y[6]
        for c in D:
            if (x[:6], y[:6], c) not in E:
                continue
            if d == 0:
                allowed = e == c
            elif e == 0:
                allowed = d == (3 - c if c < 3 else 7 - c)
            else:
                allowed = triangle(d, c, e)
            if allowed:
                yield c

    return {(p, y[:6], c) for x, y, c in prune(V, generic, directions) if x[6] == 0}


def check(G):
    Y = [
        signrow(u, v)
        for u, v in product(I, repeat=2)
        if u != v and fits(signrow(u, v), G)
    ]
    E = ordinary([decorated_edges(G, Y, t) for t in T])
    lengths = [len(E)]
    for _ in range(5):
        if not E:
            break
        E = set().union(*(anchor(G, E, p) for p in {x for x, y, c in E}))
        E = {(x, y, c) for x, y, c in E if (y, x, 3 - c if c < 3 else 7 - c) in E}
        lengths.append(len(E))
    assert not E, lengths
    return tuple(lengths)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(Counter(check(G) for G in diagonals()))
