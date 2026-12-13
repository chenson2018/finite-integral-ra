"""One ordered red hit in each direction between the two ends of 79_83.

Run python3 -B both.py. See both.md for the mathematical reductions.
"""

import json
from pathlib import Path
from aligned import checked, hints, problem as twins_formula
from itertools import product, combinations

R = (1, -1)
A = (1, -1, 2, -2)
D = range(6)


def dest(t, r):
    return t - 3 if t >= 3 else (t + r) % 3


def illegal(a, b, c):
    if a in R and b in R and c in R:
        return not (a == b == -c)
    return a == b == -c and a not in R


bad = [z for z in product(A, repeat=3) if illegal(*z)]


def separate(a, opts):
    """Try a red edge between points of the same type a."""
    S = [dest(a, r) for r in R] * 2
    C = []
    W = []
    L = []
    H = list(range(4))
    for k in opts:
        j = 4 + len(C) * 2
        C.append((k // 2, j, j + 1, R[k % 2]))
        L.append(j)
        W.append(j + 1)
    n = 4 + 2 * len(C)
    V = range(n)
    U = range(n + 2)
    F = []

    def add(*z):
        F.append(z)

    def e(i, j, d):
        return 4 * (n * i + j) + A.index(d) + 1

    for i, j in product(U, V):
        add(*(e(i, j, d) for d in A))
        for r, s in combinations(A, 2):
            add(-e(i, j, r), -e(i, j, s))
        if i == j:
            for r in R:
                add(-e(i, j, r))
        if j in H:
            add(-e(i, j, -2))
        if j in L:
            add(-e(i, j, 2))
        if i in H and j in H:
            add(e(i, j, (S[j] - S[i] + 1) % 3 - 1 or 2))
        if i in H and j in L:
            add(e(i, j, -2))
        for k in V:
            for r, s, t in bad:
                add(-e(i, j, r), -e(j, k, s), -e(i, k, t))
    for h, l, w, d in C:
        for i in H:
            if S[h] == S[i]:
                add(e(i, w, -d))
        for x, y, r in [(h, l, d), (h, w, 2), (w, l, 2)]:
            for i in U:
                for s, t, o in bad:
                    if i < n and s == r:
                        add(-e(y, i, t), -e(x, i, o))
                    if t == r:
                        add(-e(i, x, s), -e(i, y, o))
        for i in U:
            for r in R:
                for k in H + L:
                    add(-e(i, w, r), -e(i, k, r), e(k, w, -2 if k in H else 2))
        for x, v, _, r in C:
            add(-e(x, w, r), e(v, w, 2))
    for i in H:
        add(e(n + i // 2, i, R[i % 2]))
    for i in V:
        for s, t, o in bad:
            if s == 1:
                add(-e(n + 1, i, t), -e(n, i, o))
    return F


def build(target, sign, i, j, opts, use_rule):
    """P of type i hits low L of type target by sign. Y is high of colour j."""
    V = []
    H = []
    L = []
    C = []
    W = []
    F = []

    def new(side):
        v = len(V)
        V.append(v)
        side.append(v)
        return v

    def comp(x, d):
        y = new(L if x in H else H)
        w = new(W)
        C.append((x, y, w, d))
        return y

    l = new(L)
    p = new(L)
    h = comp(l, -1)
    y = new(H)
    for k in opts:
        if k < 6:
            comp([l, p, p, y, y, h][k], [1, 1, -1, 1, -1, 1][k])
        elif k == 6:
            comp(h, -1)

    # Both ordinary endpoints are sampled with their prescribed rows here.
    early = V.copy()
    # The following probes may be chosen after the witness z.
    roots = {}
    for m in range(12):
        if 10 + 3 * m not in opts:
            continue
        v = new(H if m % 4 < 2 else L)
        roots[m] = v
        for b in range(2):
            if 11 + 3 * m + b in opts:
                comp(v, R[b])
    N = len(V)
    a, z, b = range(N, N + 3)
    U = V + [a, z, b]
    T = [(x, y, w, d) if x in H else (y, x, w, -d) for x, y, w, d in C]

    def e(x, y, d):
        return 4 * (N * x + y) + A.index(d) + 1

    def g(x, t):
        return 4 * N * (N + 3) + 6 * x + t + 1

    def add(*cl):
        F.append(cl)

    def one(row):
        add(*row)
        for u, v in combinations(row, 2):
            add(-u, -v)

    for x in U:
        one([g(x, t) for t in D])
        if x in H:
            for t in range(3, 6):
                add(-g(x, t))
        for y0 in V:
            one([e(x, y0, d) for d in A])
            if x == y0:
                for r in R:
                    add(-e(x, y0, r))
            if y0 in L:
                add(-e(x, y0, 2))
            if y0 in H:
                add(-e(x, y0, -2))
            if x in H and y0 in L:
                add(e(x, y0, -2))
            for r in R:
                for t in D:
                    add(-e(x, y0, r), -g(x, t), -g(y0, t))
                    if y0 in H:
                        add(-e(x, y0, r), -g(x, t), g(y0, dest(t, r)))
                    if use_rule and x in L and y0 in L and t < 3:
                        add(-e(x, y0, r), -g(y0, t), g(x, (t - r) % 3))
            if x in H and y0 in H:
                for s, t in product(range(3), repeat=2):
                    add(-g(x, s), -g(y0, t), e(x, y0, ((t - s + 1) % 3 - 1) or 2))
            for v in V:
                for r, s, t in bad:
                    add(-e(x, y0, r), -e(y0, v, s), -e(x, v, t))
    # Conditional companions and the forced marks in the high class.
    for x, v, w, d in C:
        if x in L:
            for t in D:
                add(-g(x, t), g(v, dest(t, d)))
        else:
            for u in H:
                for t in range(3):
                    add(-g(x, t), -g(u, t), e(u, w, -d))
    # Joint triangles and the return-sign rule.
    for k, q, w, d in T:
        for x, v, r in [(k, q, d), (k, w, 2), (w, q, 2)]:
            for u in U:
                for s, t, o in bad:
                    if s == r and u < N:
                        add(-e(v, u, t), -e(x, u, o))
                    if t == r:
                        add(-e(u, x, s), -e(u, v, o))
        for u in U:
            for r in R:
                for v in H + L:
                    add(-e(u, w, r), -e(u, v, r), e(v, w, -2 if v in H else 2))
                for t in D:
                    add(-e(u, w, r), -g(u, t), -g(k, dest(t, r)))
        for x, v, _, r in C:
            add(-e(x, w, r), e(v, w, 2 if v in L else -2))
        for t in D:
            add(-g(k, t), -g(q, t))
    add(g(l, target))
    add(g(h, 0))
    add(g(y, j))
    add(g(b, j))
    if i is not None:
        add(g(a, i))
        add(g(p, i))
    for t in D:
        add(-g(p, t), g(a, t))
    d = sign
    add(e(p, l, d))
    for u in early:
        for r in A:
            add(-e(p, u, r), e(a, u, r))
            add(-e(y, u, r), e(b, u, r))
    for m, v in roots.items():
        add(e(N + m // 4, v, R[m % 2]))
    for x, v, r in [(a, b, 2), (a, z, d), (b, z, -1 if j == 1 else 1)]:
        if r in R:
            for t in D:
                add(-g(x, t), -g(v, t))
        for u in V:
            for s, t, o in bad:
                if s == r:
                    add(-e(v, u, t), -e(x, u, o))
    return F


def cases():
    yield "A", separate(0, [1, 3, 4, 6])
    yield "B", separate(3, [0, 1, 6, 7])
    yield (
        "0 to 1, sign -1",
        build(1, -1, 0, 1, [0, 1, 5, 6, 13, 14, 15, 22, 23, 24], False),
    )
    yield (
        "5 to 1, sign -1",
        build(1, -1, 5, 1, [0, 3, 4, 5, 6, 10, 12, 13, 14, 15], False),
    )
    yield (
        "4 to 1, sign -1",
        build(1, -1, 4, 1, [5, 6, 10, 11, 12, 22, 23, 25, 27, 34, 35, 36], False),
    )
    yield "5 to 1, sign 1", build(1, 1, 5, 2, [0, 10, 11, 12, 13, 14, 15], False)
    yield (
        "any to 3, sign 1",
        build(
            3,
            1,
            None,
            1,
            [4, 5, 6, 22, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 40, 42, 43, 45],
            True,
        ),
    )
    yield (
        "0 to 1, sign 1",
        build(1, 1, 0, 1, [0, 4, 10, 11, 12, 22, 23, 24, 40, 41, 42, 43, 45], True),
    )


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert checked(twins_formula("twins"), hints["twins"])
    data = json.loads(Path(__file__).with_name("both.json").read_text())
    for (case, f), (indices, lemmas) in zip(cases(), data, strict=True):
        core = [f[i] for i in indices]
        assert checked(core, lemmas), case
        print(case, len(f), len(core), len(lemmas))


if __name__ == "__main__":
    main()
