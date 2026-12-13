"""Exclude a directed triangle of forward types and arbitrary sinks.

Run with Python 3 and python-sat. See README.md for the mathematical rules.
"""

from itertools import combinations, product

from pysat.solvers import Solver

types = (0, 1, 2)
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
                not (A[i][d] & live & G[t]) for t in types for d in P[i][t]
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
    for t in types:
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


display = [s for n in range(1, 4) for s in combinations((1, 2, 3), n)]


def side(row, d):
    return [t for t in types if d in row[t]]


def valid(row):
    if any(len(side(row, d)) > 1 for d in red):
        return False
    return True


def blue_edge(p, q):
    for t in types:
        loss = 3 in q[t] and (3 not in p[t] or q[t] == (3,) and p[t] != (3,))
        if loss and all((t - 1) % 3 not in side(q, d) for d in red):
            return False
    return True


def edge(p, q, d):
    if d == 3:
        return blue_edge(p, q)
    if d == 4:
        return blue_edge(q, p)
    return all(
        (d not in p[t] or 3 in q[t]) and (3 - d not in q[t] or 3 in p[t]) for t in types
    )


def regular(p, t):
    return all(3 in p[u] for u in types if u != (t + 1) % 3) and p[(t + 1) % 3] != (3,)


P = [
    dict(zip(types, s))
    for s in product(display, repeat=3)
    if valid(dict(zip(types, s)))
]
A = [
    [0] + [sum(1 << j for j, q in enumerate(P) if edge(p, q, d)) for d in labels]
    for p in P
]
G = {t: sum(1 << i for i, p in enumerate(P) if regular(p, t)) for t in types}
live = (1 << len(P)) - 1


def stabilize():
    # The update is monotone on finite tables.
    global live
    while True:
        old = (live, [r[:] for r in A])
        live = prune(P, A, live, G)
        for i in indices(live):
            if not rooted(P, A, live, i, G):
                live ^= 1 << i
        if old == (live, A):
            break
    print("survivors", list(indices(live)), flush=True)


bad = [(a, b, c) for a, b, c in product(labels, repeat=3) if not triangle(a, b, c)]


def instance():
    # Each primary probe gets two opposite-end children, each with a return.
    H = []
    L = []
    W = []
    coupled = []
    child = []
    ret = []

    def probe(pool):
        a = len(H) + len(L) + len(W)
        pool.append(a)
        return a

    def extend(i):
        for d in red:
            j = probe(L)
            w = probe(W)
            h, l = i, j
            child.append((i, j, d))
            coupled.extend([(i, j, d), (h, w, 3), (w, l, 3)])
            ret.append((h, l, w))

    primary = [probe(H) for _ in range(4)]
    for i in primary:
        extend(i)
    fixed = {}
    # Include one reference forward probe of each type.
    for t in types:
        i = probe(H)
        fixed[i] = t
        extend(i)
    V = range(len(H) + len(L) + len(W))
    U = [-1, *V]
    live_rows = list(indices(live))
    sat = Solver(name="glucose42")
    add = sat.add_clause
    var = 0

    def choice(keys):
        nonlocal var
        cells = {}
        for key in keys:
            var += 1
            cells[key] = var
        add(list(cells.values()))
        for a, b in combinations(cells.values(), 2):
            add([-a, -b])
        return cells

    # e encodes labels and k high types. All vertices get profile f.
    e = {(i, j): choice(labels) for i in U for j in V}
    k = {i: choice(types) for i in H}
    f = {i: choice(live_rows) for i in U}

    for i, t in fixed.items():
        add([k[i][t]])
    for i in H:
        for t in types:
            add([-k[i][t]] + [f[i][a] for a in indices(G[t] & live)])
    # Ordered comparisons and ordered triangles
    for (i, j), ij in e.items():
        if j in H:
            add([-ij[4]])
        if j in L:
            add([-ij[3]])
        if i == j:
            for d in red:
                add([-ij[d]])
        else:
            for a in live_rows:
                for d in labels:
                    if live & ~A[a][d]:
                        add(
                            [-f[i][a], -ij[d]]
                            + [f[j][b] for b in indices(A[a][d] & live)]
                        )
        if j in H:
            for a in live_rows:
                for t in types:
                    add([-f[i][a], -k[j][t]] + [ij[d] for d in P[a][t]])
            if i in H:
                for t, u in product(types, repeat=2):
                    add([-k[i][t], -k[j][u], -ij[3] if u == (t + 1) % 3 else ij[3]])
        for z in V:
            jz, iz = e[j, z], e[i, z]
            for a, b, c in bad:
                add([-ij[a], -jz[b], -iz[c]])
    # Compare each coupled pair with every probe before or after it.
    for x, y, d in coupled:
        for i in live_rows:
            add([-f[x][i]] + [f[y][j] for j in indices(A[i][d] & live)])
        for r in V:
            for a, b, c in bad:
                if a == d:
                    add([-e[y, r][b], -e[x, r][c]])
        for r in U:
            for a, b, c in bad:
                if b == d:
                    add([-e[r, x][a], -e[r, y][c]])
    # If h is in F_i, high forward probes marked 3 belong to F_i
    # and those marked 4 belong to F_(i-1).
    for h, l, w in ret:
        for i in H:
            for t, u in product(types, repeat=2):
                if t != u:
                    add([-k[h][t], -k[i][u], -e[i, w][3]])
                if t != (u + 1) % 3:
                    add([-k[h][t], -k[i][u], -e[i, w][4]])
        for i in U:
            for d in red:
                # A red mark d sends all high d-targets to mark 4
                # and all low d-targets to mark 3.
                v = e[i, w][d]
                for a in live_rows:
                    add([-v, -f[i][a]] + [k[h][(u + 1) % 3] for u in side(P[a], d)])
                for j in H:
                    add([-v, -e[i, j][d], e[j, w][4]])
                for j in L:
                    add([-v, -e[i, j][d], e[j, w][3]])
        for x, y, d in child:
            add([-e[x, w][d], e[y, w][3]])

    def query(i):
        # -1 is the ordinary point under test.
        a = [f[-1][i]]
        rec = [(t, r) for t in types for r in P[i][t] if P[i][t] != (3,)]
        assert len(primary) >= len(rec)
        for z, (t, r) in zip(primary, rec):
            a.extend([k[z][t], e[-1, z][r]])
        return a

    return sat, query


def check():
    global live
    s, query = instance()
    print("variables", s.nof_vars(), "clauses", s.nof_clauses())
    for i in (22, 26):
        print("testing", P[i], flush=True)
        if s.solve(assumptions=query(i)) is not False:
            raise ValueError(i)
    s.delete()
    assert tuple(P[22].values()) == ((3,), (3,), (1, 2, 3))
    assert tuple(P[26].values()) == ((3,), (1, 3), (2, 3))
    # At this point a sink is impossible. Thus both signs occur
    # among the three forward classes, and one class is hit in full.
    live = sum(
        1 << i
        for i, p in enumerate(P)
        if all(side(p, d) for d in red) and any(3 not in p[t] for t in types)
    )
    print("profiles after the two exclusions", live.bit_count())
    stabilize()
    if live:
        raise ValueError("some profiles survived")


if __name__ == "__main__":
    check()
