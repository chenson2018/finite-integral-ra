"""Exclude bipartite ordered high comparisons with every R row full.

Run with Python 3 and python-sat. See README.md for the mathematical rules.
"""

from itertools import combinations, product

from pysat.solvers import Solver

types = (1, 2, 3)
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
B = 3


def side(row, d):
    return {t == B for t in types if d in row[t]}


def valid(row):
    if any(len(side(row, d)) != 1 for d in red):
        return False
    if all(3 not in row[t] for t in red) and any(row[t] != (t,) for t in red):
        return False
    for d in red:
        if 3 - d in row[B] and side(row, d) == {False} and row[d] != (3,):
            return False
    return True


def blue_edge(p, q):
    for t in types:
        loss = 3 in q[t] and (3 not in p[t] or q[t] == (3,) and p[t] != (3,))
        if loss and all(side(q, d) == {t == B} for d in red):
            return False

    def full(r, s):
        return all(3 not in r[t] for t in types if (t == B) == s)

    return not any(full(p, u) and full(q, not u) for u in (True, False))


def edge(p, q, d):
    if d == 3:
        return blue_edge(p, q)
    if d == 4:
        return blue_edge(q, p)
    return all(
        (d not in p[t] or 3 in q[t]) and (3 - d not in q[t] or 3 in p[t]) for t in types
    )


rows = [s for n in range(1, 4) for s in combinations((1, 2, 3), n)]
P = [dict(zip(types, s)) for s in product(rows, repeat=3) if valid(dict(zip(types, s)))]
A = [
    [0] + [sum(1 << j for j, q in enumerate(P) if edge(p, q, d)) for d in labels]
    for p in P
]
generic = {1: ((3,), (1, 3), (2, 3)), 2: ((2, 3), (3,), (1, 3)), 3: ((1,), (2,), (3,))}
G = {t: 1 << P.index(dict(zip(types, generic[t]))) for t in types}
live = (1 << len(P)) - 1


def mirror(t):
    return 3 - t if t in red else t


def reflect(i):
    return P.index({mirror(t): tuple(sorted(map(mirror, s))) for t, s in P[i].items()})


def remove(i, j, d):
    for a, b, c in ((i, j, d), (reflect(i), reflect(j), mirror(d))):
        A[a][c] &= ~(1 << b)
        A[b][reverse[c]] &= ~(1 << a)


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


def instance(first_round, final=False):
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
            j = probe(L if i in H else H)
            w = probe(W)
            h, l = (i, j) if i in H else (j, i)
            child.append((i, j, d))
            coupled.extend([(i, j, d), (h, w, 3), (w, l, 3)])
            ret.append((h, l, w))

    primary = [probe(H) for _ in range(9 if first_round else 0)]
    for i in primary:
        extend(i)
    fixed = {}
    # Also include one high of each type. For C_d take a conditional
    # high companion in sign d, necessarily in C_(3-d).
    for t in types:
        i = probe(H)
        fixed[i] = t
        extend(i)
        if t in red:
            j = probe(H)
            fixed[j] = 3 - t
            child.append((i, j, t))
            coupled.append((i, j, t))
    signed_edges = []
    # In the last round keep two fixed B columns and their mixed returns.
    special = []
    for t in red if final else ():
        a = next(i for i in H if fixed.get(i) == t)
        l = probe(L)
        h = probe(H)
        fixed[h] = B
        w = probe(W)
        child.extend([(a, l, t), (l, h, t)])
        coupled.extend([(a, l, t), (l, h, t), (h, w, 3), (w, l, 3)])
        ret.append((h, l, w))
        extend(h)
        special.append((a, t, h, l, w))
    if not first_round:
        for x in (-2, -1):
            for pool in (H, L):
                for d in red:
                    i = probe(pool)
                    signed_edges.append((x, i, d))
                    extend(i)
    # Nonnegative indices are probes. -2 and -1 denote ordinary x,y.
    V = range(len(H) + len(L) + len(W))
    U = [-2, -1, *V]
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
    e[-2, -1] = choice(labels)
    k = {i: choice(types) for i in H}
    f = {i: choice(live_rows) for i in U}

    for i, t in fixed.items():
        add([k[i][t]])
    for i, j, d in signed_edges:
        add([e[i, j][d]])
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
                    d = 3 if (t == B) == (u == B) else u if t == B else 3 - t
                    add(
                        [-k[i][t], -k[j][u], ij[d]]
                        + ([ij[3]] if t != B and u == B else [])
                    )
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
    for x, y, d in child:
        if y in H:
            for i in live_rows:
                add([-f[x][i]] + [k[y][t] for t in types if d in P[i][t]])
    # Middle marks. Label 4 at a high probe requires the opposite
    # side from h. Label 3 requires the same side as h.
    for h, l, w in ret:
        for i in H:
            for t, u in product(types, repeat=2):
                add([-k[h][t], -k[i][u], -e[i, w][4 if (t == B) == (u == B) else 3]])
        for i in U:
            for d in red:
                # A red mark d sends all high d-targets to mark 4
                # and all low d-targets to mark 3.
                v = e[i, w][d]
                for a in live_rows:
                    add([-v, -f[i][a], -k[h][B] if d in P[a][B] else k[h][B]])
                for j in H:
                    add([-v, -e[i, j][d], e[j, w][4]])
                for j in L:
                    add([-v, -e[i, j][d], e[j, w][3]])
        for x, y, d in child:
            add([-e[x, w][d], e[y, w][4 if y in H else 3]])

    # Comparison with the two fixed columns, derived in the last section.
    for a, t, h, l, w in special:
        for i in H:
            add([-k[i][3 - t], e[i, h][3]])
            add([-k[i][t], e[i, h][3 - t]])
            add([-k[i][t], e[i, w][4]])
            add([-k[i][3 - t], e[i, w][3 - t]])
        for i in U:
            for p in live_rows:
                for r in red:
                    if r in P[p][3 - t]:
                        add([-f[i][p], -e[i, w][r]])

    def query(i, j, d):
        a = [f[-2][i], f[-1][j], e[-2, -1][d]]
        if primary:
            # Witness all entries of any cell containing a sign.
            # Indices unused in a query can denote arbitrary highs.
            rec = [
                (x, t, r)
                for x, row in [(-2, P[i]), (-1, P[j])]
                for t in types
                for r in row[t]
                if row[t] != (3,)
            ]
            assert len(primary) >= len(rec)
            for z, (x, t, r) in zip(primary, rec):
                a.extend([k[z][t], e[x, z][r]])
        return a

    return sat, query, special, e, f


first = [
    (11, 10, 1),
    (11, 10, 3),
    (19, 10, 3),
    (10, 20, 3),
    (10, 21, 3),
    (10, 22, 3),
    (10, 27, 3),
    (10, 28, 3),
    (10, 35, 3),
    (14, 25, 3),
    (17, 10, 3),
    (21, 10, 3),
    (22, 10, 3),
    (27, 10, 3),
    (28, 10, 3),
    (35, 10, 3),
]
second = [(10, 11, 3), (13, 13, 1)]
third = [(13, 1, 1)]


def check():
    stabilize()
    for step, queries in enumerate((first, second, third), 1):
        s, assume, _, _, _ = instance(first_round=(step == 1))
        print(
            "round",
            step,
            "variables",
            s.nof_vars(),
            "clauses",
            s.nof_clauses(),
            flush=True,
        )
        for i, j, d in queries:
            assert live >> i & 1 and live >> j & 1 and A[i][d] >> j & 1
            if s.solve(assumptions=assume(i, j, d)) is not False:
                raise ValueError(("query survived", i, j, d))
            remove(i, j, d)
        print(len(queries), "unsatisfiable queries")
        s.delete()
        stabilize()
    c1, c2 = [next(indices(G[t])) for t in red]
    first_targets = A[c1][1] & live
    shared = first_targets & A[c2][1]
    print("C1 positive targets", list(indices(first_targets)))
    print("shared with C2", list(indices(shared)))
    # Every first target has a high target in B.
    # Every shared target sends both signs exclusively to B.
    assert all(any(r in P[i][B] for r in red) for i in indices(first_targets))
    assert all(all(r in P[i][B] for r in red) for i in indices(shared))
    # Both kinds of initial low profile must admit the indicated B target.
    for t in red:
        src = next(indices(G[t]))
        opp = next(indices(G[3 - t]))
        assert all(t in P[i][B] for i in indices(A[src][t] & live))
        assert all(
            all(d in P[i][B] for d in red)
            for i in indices(A[src][t] & A[opp][t] & live)
        )
    finish()


def finish():
    global P, A, G, live
    s, assume, special, e, f = instance(False, final=True)
    h, g = (row[2] for row in special)
    print("final variables", s.nof_vars(), "clauses", s.nof_clauses(), flush=True)
    count = 0

    def possible(lits):
        nonlocal count
        count += 1
        return s.solve(assumptions=lits) is not False

    # Add the two labels to each ordinary profile. Rejection of a single
    # profile also allows a free second point, which always exists.
    Y = [
        (i, d, r)
        for i in indices(live)
        for d, r in product(P[i][B], repeat=2)
        if possible([f[-2][i], e[-2, h][d], e[-2, g][r]])
    ]
    Q = [P[i] for i, _, _ in Y]
    edges = [[0] * 5 for _ in Y]
    for v, (i, d, r) in enumerate(Y):
        for x, (j, p, q) in enumerate(Y):
            for c in (1, 3):
                if not (A[i][c] >> j & 1 and triangle(c, p, d) and triangle(c, q, r)):
                    continue
                extra = [e[-2, h][d], e[-2, g][r], e[-1, h][p], e[-1, g][q]]
                if possible(assume(i, j, c) + extra):
                    edges[v][c] |= 1 << x
                    edges[x][reverse[c]] |= 1 << v
    s.delete()
    print("final queries", count, "decorated profiles", len(Y), flush=True)
    pattern = {1: (2, 3), 2: (3, 1), 3: (3, 3)}
    targets = {
        t: sum(
            1 << a
            for a, (i, d, r) in enumerate(Y)
            if (G[t] >> i) & 1 and (d, r) == pattern[t]
        )
        for t in types
    }
    P, A, G, live = Q, edges, targets, (1 << len(Y)) - 1
    stabilize()
    if live:
        raise ValueError("surviving decorated profile")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
