"""Ordered labels in path components accompanied by isolated edges."""
from itertools import combinations, product

from turns import R, sampling


def graph(case):
    n = int(case[0])
    leaf = case[1] == 'L'
    count = int(case[1]) if case[1].isdigit() else 1
    sides = [2 * (-1)**i for i in range(n)] + [2] * leaf + [2, -2] * count
    edges = [(i, i + 1) for i in range(n - 1)]
    if leaf:
        edges.append((3, n))
    edges += [(i, i + 1) for i in range(n + leaf, len(sides), 2)]
    adjacent = [set() for _ in sides]
    for i, j in edges:
        adjacent[i].add(j)
        adjacent[j].add(i)
    return sides, edges, adjacent


def setup(case):
    sides, edges, adj = graph(case)
    roots = range(len(sides))
    returns = []
    witnesses = []
    facts = [(1, 2, 1)]
    for i, j in edges:
        h, l = (i, j) if sides[i] == 2 else (j, i)
        w = len(sides)
        sides.append(0)
        returns.append((h, l, w, 0))
        facts.extend([(h, w, 2), (l, w, -2)])
        for a, b in product(R, R):
            witnesses.extend([(h, w, a, b), (w, l, a, b)])
    for i, j in combinations(roots, 2):
        if sides[i] != sides[j] and j not in adj[i]:
            for a, b in product(R, R):
                witnesses.append((i, j, a, b))
    children = []
    for i, d in product(roots, R):
        j = len(sides)
        sides.extend([-sides[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if sides[i] == 2 else (j, i, j + 1, -d))
    return sides, returns, children, witnesses, facts


def problem(case, selected, use=None):
    sides, returns, children, witnesses, facts = setup(case)
    _, edges, adj = graph(case)
    roots = range(len(adj))
    if use is not None:
        witnesses = [witnesses[i] for i in use]
    f, e = sampling(sides, returns, children, witnesses, sink=selected)
    for i, j, d in facts:
        f.append([e(i, j, d)])
    for i, b in enumerate(sides):
        if b:
            for j, c in enumerate(sides):
                if c == -b:
                    f.append([-e(i, j, c), e(j, i, b)])
    for i, j, d in children:
        f.append([-e(i, j, sides[j])])
        for k in (i, j):
            f.append([-e(i, j, -d), e(k, j + 1, sides[k])])

    # Assign the sampled targets and conditional companions to classes.
    rows = range(len(sides) + len(witnesses))
    fresh = 4 * len(rows) * len(sides)
    classes = {i: {i: 0} for i in roots}
    for i, j, d in children:
        choices = classes[j] = {}
        options = set().union(*(adj[q] for q in classes[i]))
        for k in sorted(options):
            fresh += 1
            choices[k] = fresh
        f.append(list(choices.values()))
    for i, j in combinations(classes, 2):
        for a, u in classes[i].items():
            for b, v in classes[j].items():
                prefix = [-k for k in (u, v) if k]
                if sides[i] == sides[j]:
                    if adj[a] <= adj[b] or adj[b] <= adj[a]:
                        f.append(prefix + [e(i, j, sides[j])])
                        f.append(prefix + [e(j, i, sides[i])])
                elif b not in adj[a]:
                    f.append(prefix + [e(i, j, sides[j])])
                else:
                    f.append(prefix + [-e(i, j, sides[j])])
                    if len(adj[a]) == len(adj[b]) == 1:
                        for x in rows:
                            f.append(prefix + [e(x, i, sides[i]), e(x, j, sides[j])])
    for leaf in roots:
        if len(adj[leaf]) != 1:
            continue
        (u,) = adj[leaf]
        for h in sorted(adj[u] - {leaf}):
            for v in sorted(adj[h] - {u}):
                for d in R:
                    for i, j, s in ((u, h, -d), (h, v, -d), (v, h, d)):
                        f.append([-e(h, u, d), e(i, j, s)])
    return f
