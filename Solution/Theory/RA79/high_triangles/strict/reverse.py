"""Check the three cases with reverse probes.

Run with python-sat. See README.md for definitions and mathematical details.
"""

from itertools import combinations, product
from sys import argv

from pysat.formula import IDPool
from pysat.solvers import Solver

labels = range(1, 5)
reverse = [0, 2, 1, 4, 3]


def triangle(d, b, a):
    # Labels x to y, y to z, x to z.
    if d == 0:
        return a == b
    if b == 0:
        return d == a
    if a == 0:
        return d == reverse[b]
    if max(a, b, d) <= 2:
        return d == b != a
    if min(a, b, d) >= 3:
        return d != b or d == a
    return True


needs = {
    d: [(a, b) for a, b in product(labels, repeat=2) if triangle(d, b, a)]
    for d in (1, 3)
}


def indices(bits):
    while bits:
        yield (bits & -bits).bit_length() - 1
        bits &= bits - 1


def prune(P, A, live, G):
    # A[i][d] stores possible neighbours in direction d as a bit set.
    changed = True
    while changed:
        changed = False
        for i in indices(live):
            for d in (1, 3):
                for j in indices(A[i][d] & live):
                    if any(not (A[i][a] & A[j][b] & live) for a, b in needs[d]):
                        A[i][d] &= ~(1 << j)
                        A[j][reverse[d]] &= ~(1 << i)
                        changed = True
            if any(not (A[i][d] & live) for d in labels) or any(
                not (A[i][d] & live & G[t]) for t in G for d in P[i][t]
            ):
                live &= ~(1 << i)
                changed = True
    return live


def rooted(P, A, live, r, T):
    # Each entry is a profile together with the label from the chosen root.
    Y = [(r, 0)] + [(i, d) for d in labels for i in indices(A[r][d] & live)]
    Q = [P[i] for i, _ in Y]
    B = [
        [0]
        + [
            sum(
                1 << b
                for b, (j, e) in enumerate(Y)
                if A[i][c] & (1 << j) and triangle(d, c, e)
            )
            for c in labels
        ]
        for i, d in Y
    ]
    G = {t: sum(1 << a for a, (i, d) in enumerate(Y) if (T[t] >> i) & 1) for t in T}
    for t in G:
        G[t] &= sum(1 << i for i, (_, d) in enumerate(Y) if d in P[r][t])
    M = (1 << len(Y)) - 1
    while True:
        M = prune(Q, B, M, G)
        if not M & 1:
            return False
        remaining = M & (1 | B[0][1] | B[0][2] | B[0][3] | B[0][4])
        if remaining == M:
            break
        M = remaining
    for a, (i, d) in enumerate(Y):
        if not M & (1 << a):
            A[r][d] &= ~(1 << i)
            A[i][reverse[d]] &= ~(1 << r)
    return True


red = (1, 2)
bad = [(a, b, c) for a, b, c in product(labels, repeat=3) if not triangle(a, b, c)]


def inp(t):
    return t % 3


def out(t):
    if t < 3:
        return (t + 1) % 3
    if t < 6:
        return (t - 1) % 3
    return None


def req(t, u):
    return out(t) == inp(u)


def can(t, u, m):
    return req(t, u) or (m == 2 and t == 3 and u == 4)


def tail(row, t, m, d):
    targets = [u for u in row if d in row[u]]
    return bool(targets) and all(can(u, t, m) for u in targets)


def regular(row, t, m):
    for u in row:
        if req(t, u) and row[u] == (3,):
            return False
        if not can(t, u, m):
            if 3 not in row[u]:
                return False
            if inp(t) != inp(u) and not any(tail(row, u, m, d) for d in red):
                return False
    return True


def edge(p, q, d, m):
    if d == 4:
        return edge(q, p, 3, m)
    if d in red:
        return all(
            (d not in p[t] or 3 in q[t]) and (3 - d not in q[t] or 3 in p[t]) for t in p
        )
    for t in p:
        loss = 3 in q[t] and (3 not in p[t] or (q[t] == (3,) and p[t] != (3,)))
        if loss and not any(tail(q, t, m, a) for a in red):
            return False
    return True


def transform(row, shift, flip):
    return {
        t // 3 * 3 + (t + shift) % 3: tuple(
            sorted(3 - d if flip and d in red else d for d in cell)
        )
        for t, cell in row.items()
    }


def rotations(m):
    return range(3) if m == 3 else (0,)


def problem(m, tables=None):
    # The first problem projects a single ordinary profile. Subsequent
    # problems test a low neighbour, with admissible profiles and edges.
    T = list(range(m + 3))
    K = T + [6, 7, 8]
    project = tables is None
    s = Solver(name="glucose42")
    add = s.add_clause
    var = IDPool().id

    def one(a):
        add(a)
        for i, j in combinations(a, 2):
            add([-i, -j])

    def e(i, j, d):
        return var(("e", i, j, d))

    def k(i, t):
        return var(("k", i, t))

    def r(i, t, d):
        return var(("r", i, t, d))

    def u(i, d, t):
        return var(("tail", i, d, t))

    def f(i, a):
        return var(("f", i, a))

    x = -1
    H, L, W, V = [], [], [], []
    coupled, children, returns = [], [], []

    def probe(group):
        i = len(V)
        V.append(i)
        group.append(i)
        return i

    def extend(i):
        for d in red:
            j = probe(L if i in H else H)
            w = probe(W)
            h, l = (i, j) if i in H else (j, i)
            children.append((i, j, d))
            coupled.extend([(i, j, d), (h, w, 3), (w, l, 3)])
            returns.append((h, l, w))

    primary = [probe(H) for _ in range(len(T) + (4 if project else 0))]
    for i in primary:
        extend(i)
        if i in T:
            add([k(i, i)])
        else:
            add([k(i, t) for t in T])

    if not project:
        P, D, live, low = tables
        for d in red:
            l = probe(L)
            if d == 1:
                chosen = l
            add([e(x, l, d)])
            extend(l)

    U = V + [x]
    if not project:
        for i in U:
            add([f(i, a) for a in indices(live)])
            for a in indices(live):
                for t in T:
                    for d in (1, 2, 3):
                        add([-f(i, a), r(i, t, d) if d in P[a][t] else -r(i, t, d)])
            for j in L:
                for a in indices(live):
                    for d in red:
                        if (a, d) in low:
                            add(
                                [-e(i, j, d), -f(i, a)]
                                + [f(j, b) for b in indices(low[a, d] & live)]
                            )

    def pair(i, j, d, B):
        # B is a disjunction of conditions exempting this constraint.
        if d in red:
            for t in T:
                add(B + [-r(i, t, d), r(j, t, 3)])
                add(B + [-r(j, t, 3 - d), r(i, t, 3)])
        else:
            a, b = (i, j) if d == 3 else (j, i)
            for t in T:
                q = B + [u(b, 1, t), u(b, 2, t)]
                add(q + [r(a, t, 3), -r(b, t, 3)])
                for c in red:
                    add(q + [-r(a, t, c), r(b, t, 1), r(b, t, 2)])
        if not project:
            bound(i, j, d, B)

    def bound(i, j, d, B):
        for a in indices(live):
            if live & ~D[a][d]:
                add(B + [-f(i, a)] + [f(j, b) for b in indices(live & D[a][d])])

    # High types, generic profiles and ordered high comparisons.
    for i in H:
        one([k(i, t) for t in K])
        for t in K:
            for a in T:
                if req(t, a):
                    add([-k(i, t), r(i, a, 1), r(i, a, 2)])
                elif not can(t, a, m):
                    add([-k(i, t), r(i, a, 3)])
                    if inp(t) != inp(a):
                        add([-k(i, t), u(i, 1, a), u(i, 2, a)])
        for j in H:
            for t, a in product(K, repeat=2):
                if req(t, a):
                    add([-k(i, t), -k(j, a), -e(i, j, 3)])
                elif not can(t, a, m):
                    add([-k(i, t), -k(j, a), e(i, j, 3)])

    def common(t, a):
        return any(can(b, t, m) and can(b, a, m) for b in T)

    for i in U:
        for t in T:
            add([r(i, t, d) for d in (1, 2, 3)])
        for d in red:
            for t in T:
                add([-u(i, d, t)] + [r(i, a, d) for a in T if can(a, t, m)])
                for a in T:
                    if req(t, a):
                        add([-r(i, t, d), -r(i, a, d)])
                    if not can(a, t, m):
                        add([-u(i, d, t), -r(i, a, d)])
                    if not common(a, t):
                        add([-u(i, d, t), -u(i, d, a)])
        for j in V:
            one([e(i, j, d) for d in labels])
            if j in H:
                add([-e(i, j, 4)])
            if j in L:
                add([-e(i, j, 3)])
            if i == j:
                for d in red:
                    add([-e(i, j, d)])
            for d in labels:
                pair(i, j, d, [-e(i, j, d)])
            for z in V:
                for a, b, c in bad:
                    add([-e(i, j, a), -e(j, z, b), -e(i, z, c)])
            if j in H:
                for t in T:
                    for d in (1, 2, 3):
                        add([-k(j, t), -e(i, j, d), r(i, t, d)])
                for t, a in product(K, T):
                    for d in red:
                        if not can(t, a, m):
                            add([-k(j, t), -e(i, j, d), -u(i, d, a)])
                        if req(t, a) or req(a, t):
                            add([-k(j, t), -e(i, j, d), -r(i, a, d)])

    # The ordered labels need not agree with the prescribed joint labels.
    for i, j, d in coupled:
        pair(i, j, d, [])
        for z in U:
            for a, b, c in bad:
                if b == d:
                    add([-e(z, i, a), -e(z, j, c)])
                if a == d and z in V:
                    add([-e(j, z, b), -e(i, z, c)])

    # The high conditional probe has a generic type t as the parent
    # varies. Its marginal j keeps the output, possibly changing input.
    for i, j, d in children:
        if j not in H:
            continue
        b = {t: var(("local", j, t)) for t in K}
        one(list(b.values()))
        for t in K:
            add([-b[t]] + [k(j, a) for a in K if out(a) == out(t)])
            if t in T:
                add([-b[t], r(i, t, d)])
            for a in T:
                if not can(t, a, m):
                    add([-b[t], -u(i, d, a)])
                if req(t, a) or req(a, t):
                    add([-b[t], -r(i, a, d)])

    for h, l, w in returns:
        for t in T:
            for i in H:
                for a in K:
                    if not can(a, t, m):
                        add([-k(h, t), -k(i, a), -e(i, w, 4)])
                    if not common(a, t):
                        add([-k(h, t), -k(i, a), -e(i, w, 3)])
            for i in U:
                for d in red:
                    add([-k(h, t), -e(i, w, d), u(i, d, t)])
        for i in U:
            for d in red:
                for j in H:
                    add([-e(i, w, d), -e(i, j, d), e(j, w, 4)])
                for j in L:
                    add([-e(i, w, d), -e(i, j, d), e(j, w, 3)])
        for i, j, d in children:
            add([-e(i, w, d), e(j, w, 4 if j in H else 3)])

    if project:
        # Witness every label listed at x, including every blue miss.
        for t in T:
            for d in (1, 2, 3):
                clause = [-r(x, t, d), e(x, t, d)]
                for j in primary[len(T) :]:
                    obs = var(("obs", j, t, d))
                    clause.append(obs)
                    add([-obs, k(j, t)])
                    add([-obs, e(x, j, d)])
                add(clause)
        return s, r

    # Choose the active representatives missed by x whenever possible.
    for t in T:
        add([-r(x, t, 3), e(x, t, 3)])

    def witness(h, y):
        # If x < y and [y,h] is red, sample y and complete x,y by z.
        z = ("z", h, y)
        guard = [e(y, h, 3), -e(x, y, 3)]
        add(guard + [f(z, a) for a in indices(live)])
        bound(x, z, 1, guard)
        for d in red:
            bound(y, z, d, guard + [-e(y, h, d)])
        for j in V:
            add(guard + [e(z, j, d) for d in labels])
            for a, b in combinations(labels, 2):
                add([-e(z, j, a), -e(z, j, b)])
            if j in H:
                add([-e(z, j, 4)])
                for a in indices(live):
                    for t in T:
                        add([-f(z, a), -k(j, t)] + [e(z, j, d) for d in P[a][t]])
            if j in L:
                add([-e(z, j, 3)])
            for d in labels:
                bound(z, j, d, [-e(z, j, d)])
            for a, b, c in bad:
                if a == 1:
                    add([-e(z, j, b), -e(x, j, c)])
                if a in red:
                    add([-e(y, h, a), -e(z, j, b), -e(y, j, c)])
                for i in V:
                    add([-e(z, i, a), -e(i, j, b), -e(z, j, c)])
        for i, j, d in coupled:
            for a, b, c in bad:
                if b == d:
                    add([-e(z, i, a), -e(z, j, c)])
        for i, j, w in returns:
            for d in red:
                for a in indices(live):
                    for t in T:
                        if not tail(P[a], t, m, d):
                            add([-f(z, a), -e(z, w, d), -k(i, t)])
                for b in H:
                    add([-e(z, w, d), -e(z, b, d), e(b, w, 4)])
                for b in L:
                    add([-e(z, w, d), -e(z, b, d), e(b, w, 3)])

    for i, h, d in children:
        if i == chosen:
            for y in T:
                witness(h, y)
    return s, f, chosen


def initial(m):
    s, r = problem(m)
    T = list(range(m + 3))
    P = []
    while True:
        ok = s.solve()
        if ok is False:
            break
        if ok is not True:
            raise ValueError(ok)
        model = set(s.get_model())
        row = {t: tuple(d for d in (1, 2, 3) if r(-1, t, d) in model) for t in T}
        for shift, flip in product(rotations(m), range(2)):
            p = transform(row, shift, flip)
            if p in P:
                continue
            P.append(p)
            s.add_clause(
                [
                    -r(-1, t, d) if d in p[t] else r(-1, t, d)
                    for t in T
                    for d in (1, 2, 3)
                ]
            )
    s.delete()
    return sorted(P, key=lambda p: [p[t] for t in T])


def check(m):
    P = initial(m)
    T = list(range(3 + m))
    D = [
        [0] + [sum(1 << j for j, q in enumerate(P) if edge(p, q, d, m)) for d in labels]
        for p in P
    ]
    G = {t: sum(1 << i for i, p in enumerate(P) if regular(p, t, m)) for t in T}
    live = (1 << len(P)) - 1
    print(m, "initial", len(P), flush=True)

    def cut(live):
        live = prune(P, D, live, G)
        if live.bit_count() <= 75:
            for i in indices(live):
                if not rooted(P, D, live, i, G):
                    live &= ~(1 << i)
            live = prune(P, D, live, G)
        print(
            m,
            "profiles",
            live.bit_count(),
            [(g & live).bit_count() for g in G.values()],
            flush=True,
        )
        return live

    M = {
        (a, j, v): P.index(transform(p, j, v))
        for a, p in enumerate(P)
        for j in rotations(m)
        for v in (0, 1)
    }
    live = cut(live)
    low = {}
    for _ in range(5):
        if not live:
            return
        s, f, l = problem(m, (P, D, live, low))
        for a in indices(live):
            if any(M[a, j, 0] < a and live & (1 << M[a, j, 0]) for j in rotations(m)):
                continue
            keep = []
            for b in indices(live & D[a][1] & low.get((a, 1), live)):
                s.conf_budget(4000)
                if s.solve_limited(assumptions=[f(-1, a), f(l, b)]) is not False:
                    keep.append(b)
            for j, v in product(rotations(m), range(2)):
                low[M[a, j, v], 1 + v] = sum(1 << M[b, j, v] for b in keep)
        s.delete()
        for a in indices(live):
            if any(not (live & low[a, d]) for d in red):
                live &= ~(1 << a)
        live = cut(live)
        if (
            m == 3
            and all(any(d in P[i][t] for t in T) for i in indices(live) for d in red)
            and all(
                (3 not in P[i][a] if req(t, a) else P[i][a] == (3,))
                for t in T
                for i in indices(live & G[t])
                for a in T
            )
        ):
            print("six active types uniform")
            return
    if live:
        for i in indices(live):
            print(i, P[i], [t for t in T if G[t] >> i & 1])
        raise ValueError("incomplete")


for case in map(int, argv[1:] or [1, 2, 3]):
    if case not in (1, 2, 3):
        raise ValueError(case)
    check(case)
