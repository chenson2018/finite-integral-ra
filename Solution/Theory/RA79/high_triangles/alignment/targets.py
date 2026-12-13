"""A finite-cover obstruction arbitrarily far out at one end of 79_83."""
import json
from itertools import combinations, product
from pathlib import Path

from aligned import A, R, bad, checked

cases = {
    "00": [0, 1, 6, 7],
    "11": [1, 3, 4, 6],
}


def independence(case):
    # Ordinary vertices in order along a red arrow.
    colours = [c for p in case for c in divmod(int(p), 2)]
    high = list(range(len(colours)))
    low = []
    returns = []
    for k in cases[case]:
        i, bit = divmod(k, 2)
        j = len(high) + 2 * len(low)
        low.append(j)
        returns.append((i, j, j + 1, R[bit]))
    n = len(high) + 2 * len(low)
    V = range(n)
    U = range(n + len(case))
    F = []

    def add(*c):
        F.append(list(c))

    def e(i, j, d):
        return 4 * (n * i + j) + A.index(d) + 1

    for i, j in product(U, V):
        add(*(e(i, j, d) for d in A))
        for a, b in combinations(A, 2):
            add(-e(i, j, a), -e(i, j, b))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
        if j in high:
            add(-e(i, j, -2))
        if j in low:
            add(-e(i, j, 2))
        if i in high and j in high:
            if colours[i] == colours[j]:
                add(e(i, j, 2))
            else:
                add(e(i, j, 1), e(i, j, -1))
        if i in high and j in low:
            add(e(i, j, -2))
        for k in V:
            for a, b, c in bad:
                add(-e(i, j, a), -e(j, k, b), -e(i, k, c))
    for h, l, w, d in returns:
        for i in high:
            if colours[i] == colours[h]:
                add(e(i, w, -d))
        for i, j, r in ((h, l, d), (h, w, 2), (w, l, 2)):
            for k in U:
                for a, b, c in bad:
                    if a == r and k < n:
                        add(-e(j, k, b), -e(i, k, c))
                    if b == r:
                        add(-e(k, i, a), -e(k, j, c))
        for i in U:
            for a in R:
                for k in high:
                    add(-e(i, w, a), -e(i, k, a), e(k, w, -2))
                for k in low:
                    add(-e(i, w, a), -e(i, k, a), e(k, w, 2))
        for x, y, _, a in returns:
            add(-e(x, w, a), e(y, w, 2))
    for i in high:
        add(e(n + i // 2, i, R[i % 2]))
    for k in V:
        for a, b, c in bad:
            if a == 1:
                add(-e(n + 1, k, b), -e(n, k, c))
    return F


def problem(colors, source, target, d=1, q=1, r=-1, rule=0, opts=(), ordered_only=False):
    """Two low probes P and L. If ordered, sample a from P after b from Y."""
    V, high, low, children = [], [], [], []

    def new(side):
        i = len(V)
        V.append(i)
        side.append(i)
        return i

    def child(i, sign):
        j = new(high if i in low else low)
        children.append((i, j, new([]), sign))
        return j

    p, l = new(low), new(low)
    if ordered_only:
        for i in (p, l):
            for s in R:
                j = child(i, s)
                for t in R:
                    child(j, t)
    else:
        h, y = child(l, r), child(p, q)
        for k in opts:
            if k < 7:
                child([l, p, p, y, y, h, h][k], [1, 1, -1, 1, -1, 1, -1][k])
    early = V.copy()
    roots = []
    for m in range(8):
        k = 10 + 3 * m
        if k in opts:
            j = new(high if m % 4 < 2 else low)
            roots.append((m // 4, j, R[m % 2]))
            for u in (1, 2):
                if k + u in opts:
                    child(j, R[u - 1])
    n = len(V)
    a, b, z = range(n, n + 3)
    U = V if ordered_only else V + [a, b, z]
    typed = set(high + low + ([] if ordered_only else [a, b]))
    D = range(2 * colors)
    H = (0, 3) if colors == 2 else (0, 1, 2)
    F = []

    def e(i, j, s):
        return 4 * (n * i + j) + A.index(s) + 1

    def g(i, t):
        return 4 * n * len(U) + 6 * i + t + 1

    def dest(t, s):
        if colors == 2:
            return 3 - 3 * (t // 2 if s == 1 else t % 2)
        return (t + s) % 3 if t < 3 else t - 3

    def add(*c):
        F.append(list(c))

    def one(row):
        add(*row)
        for x, u in combinations(row, 2):
            add(-x, -u)

    for i in typed:
        one([g(i, t) for t in D])
        if i in high:
            add(*(g(i, t) for t in H))
    for i, j in product(U, V):
        one([e(i, j, s) for s in A])
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
        if j in high:
            add(-e(i, j, -2))
        if j in low:
            add(-e(i, j, 2))
        if i in high and j in low:
            add(e(i, j, -2))
        if i in typed and j in typed:
            for s, t in product(R, D):
                add(-e(i, j, s), -g(i, t), -g(j, t))
                if j in high:
                    add(-e(i, j, s), -g(i, t), g(j, dest(t, s)))
                if i in low and j in low and rule:
                    if colors == 2:
                        u = ([1, 3, 0, 2] if s == 1 else [2, 0, 3, 1])[t]
                        add(-e(i, j, s), -g(j, t), g(i, u))
                    elif t < 3:
                        exception = [g(i, t + 3)] if rule == 1 else []
                        add(-e(i, j, s), -g(j, t), g(i, (t - s) % 3), *exception)
            if i in high and j in high:
                for t, u in product(H, repeat=2):
                    if t != u:
                        signs = R if colors == 2 else ((u - t + 1) % 3 - 1,)
                        add(-g(i, t), -g(j, u), *(e(i, j, s) for s in signs))
        for k in V:
            for s, t, c in bad:
                add(-e(i, j, s), -e(j, k, t), -e(i, k, c))

    def pair(i, j, sign):
        for k in U:
            for s, t, c in bad:
                if s == sign and k < n:
                    add(-e(j, k, t), -e(i, k, c))
                if t == sign:
                    add(-e(k, i, s), -e(k, j, c))

    for i, j, w, sign in children:
        if i in low:
            for t in D:
                add(-g(i, t), g(j, dest(t, sign)))
            k, blue = j, -2
        else:
            k, blue = i, 2
            for x, t in product(high, H):
                add(-g(i, t), -g(x, t), e(x, w, -sign))
        for t in D:
            add(-g(i, t), -g(j, t))
        pair(i, j, sign)
        pair(i, w, blue)
        pair(w, j, blue)
        for x, s in product(U, R):
            for u in high + low:
                add(-e(x, w, s), -e(x, u, s), e(u, w, -2 if u in high else 2))
            if x in typed:
                for t in D:
                    add(-e(x, w, s), -g(x, t), -g(k, dest(t, s)))
        for x, u, _, s in children:
            add(-e(x, w, s), e(u, w, -2 if u in high else 2))
    add(g(p, source))
    add(g(l, target))
    if ordered_only:
        add(e(p, l, 1))
        return F
    add(e(p, l, d))
    for x, u in ((a, p), (b, y)):
        for t in D:
            add(-g(u, t), g(x, t))
        for k, s in product(early, A):
            add(-e(u, k, s), e(x, k, s))
    for x, j, s in roots:
        add(e(n + x, j, s))
    add(e(y, h, 1), e(y, h, -1))
    for x, u, sign in ((a, b, 2), (a, z, d), (b, z, 0)):
        for k in V:
            for s, t, c in bad:
                if sign == s or (not sign and s in R):
                    condition = [] if sign else [-e(y, h, s)]
                    add(-e(u, k, t), -e(x, k, c), *condition)
    return F


def extra():
    yield "test 1", problem(2, 0, 1, 1, 1, -1, 0, [3, 10, 12, 19, 21, 22, 23, 25, 26, 27])
    yield "test 2", problem(2, 0, 3, 1, 1, 1, 0, [3, 10, 12, 22, 23, 25, 26, 27])
    yield "test 3", problem(2, 1, 3, 1, 1, 1, 0, [3, 4, 5, 6, 10, 11, 22, 23, 25, 27])
    yield "test 4", problem(2, 1, 2, 1, 1, 1, 0, [3, 5, 10, 11, 12, 25, 27])
    yield "test 5", problem(3, 0, 1, -1, 1, -1, 0, [0, 3, 4, 5, 6, 13, 14, 15])
    yield "test 6", problem(3, 5, 1, -1, -1, -1, 0, [0, 5, 10, 11, 12, 13, 15, 22, 24])
    yield "test 7", problem(3, 5, 1, 1, 1, -1, 0, [0, 3, 10, 12, 13, 14, 15])
    yield "test 8", problem(3, 4, 1, -1, 1, -1, 1, [0, 13, 14, 15, 22, 23, 24])
    yield "test 9", problem(3, 0, 1, 1, 1, -1, 2, [0, 4, 10, 11, 22, 23, 24, 28, 29, 30])
    yield "test 10", problem(3, 5, 3, 1, 1, -1, 2, [3, 4, 10, 12, 28, 30, 31, 33])
    yield "test 11", problem(3, 4, 3, 1, 1, -1, 2, [3, 4, 25, 26, 27, 28, 30, 31, 32])
    yield "order 02", problem(2, 0, 2, rule=1, ordered_only=True)
    yield "order 10", problem(2, 1, 0, rule=1, ordered_only=True)


if __name__ == "__main__":
    proofs = json.loads(Path(__file__).with_name("targets.json").read_text())
    for case in cases:
        f = independence(case)
        if not checked(f, proofs[case]):
            raise ValueError("invalid proof")
        print(case, len(f), len(proofs[case]))
    for case, f in extra():
        indices, lemmas = proofs[case]
        core = [f[i] for i in indices]
        if not checked(core, lemmas):
            raise ValueError("invalid proof")
        print(case, len(f), len(core), len(lemmas))
