# Released under Apache 2.0 license as described in the file LICENSE.
"""One-sided six-high-column obstruction. Standalone Python 3, assertions enabled."""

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
    if (
        c < 3
        and (x[:6].count(3) == 5 or y[:6].count(3) == 5)
        and any(x[j] < 3 and y[j] < 3 for j in I)
    ):
        return False
    return all(triangle(c, b, a) for a, b in zip(x, y))


def fits(x, G):
    return all(edge(x, g, x[j]) for j, g in enumerate(G))


def lows(G, t):
    for b, c in product([0, 1], range(6)):
        col = signrow(2 * t + b, 2 * t + 1 - b, 4)
        if c < 2:
            low = signrow(2 * t + c, 2 * t + 1 - c) + (4,)
        else:
            low = tuple((1 + c % 2) if j == 2 * t + c // 2 - 1 else 3 for j in I) + (4,)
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
        and triangle(x[h], d, x[6])
        and fits(x, K)
    )
