"""Ordered labels in path components accompanied by isolated edges."""
import gzip
from itertools import combinations, product
import json
from pathlib import Path

from traces import Selection
from turns import R, replay, sampling


TABLES = {
    '8+': ('0040406010', '0002010504', '4000404030', '0400020305', '3010004060',
           '0404000403', '6020100040', '0504040002', '4040201000', '0201040400'),
    '8-': ('0040407030', '0002020205', '4000403030', '0100040406', '4040001060',
           '0304000403', '2020200050', '0704040003', '7070707000', '0707070700'),
}
CASES = ('7L', '8L', '72', '82', '63', '7X', *TABLES)


VECTORS = [tuple((1, -1, 2, -2)["+-<>".index(c)] for c in row)
           for row in """
+>+-<+<-> +>+-<+<<+ +>+-<+<<- +>+-<+<<> +>+-<><->
+>+-<><<+ +>+-<><<- +>+-<><<> +>+><+<-> +>+><+<<>
+>+><-<-> +>+><-<<> +><-<+<-> ->+-<+<-> ->+-<+<<+
->+-<+<<- ->+-<+<<> ->+-<><-> ->+-<><<+ ->+-<><<-
->+-<><<> ->->+-<<+ ->->+-<<- ->->+-<<> ->->+>+<+
->->+>+<- ->->+><<+ ->->+><<- -><+<>+<+ -><+<>+<-
-><+<>+<> -><+<><<+ -><+<><<- -><+<><<> -><-<>+<+
-><-<>+<- -><-<>+<> -><-<><<+ -><-<><<- -><-<><<>
<+->+-<<+ <+->+-<<- <+->+-<<> <+->+>+<+ <+->+>+<-
<+->+>+<> <+->+><<+ <+->+><<- <+->+><<> <+<>->-+>
<+<>->-<> <+<><+<+> <+<><+<-> <+<><-<+> <+<><-<->
<+<><><+> <+<><><-> <-<+->++> <-<+->+<+ <-<+->+<-
<-<+->+<> <-<+->-+> <-<+->-<+ <-<+->-<- <-<+->-<>
<-<+-><+> <-<+<>-+> <-<+<><+> <-<+<><-> <-<>->-+>
<-<>->-<> <-<><+<+> <-<><+<-> <-<><-<+> <-<><-<->
<-<><><+> <-<><><-> <>+-<+<-> <>->+-<<+ <>->+-<<-
<>->+-<<> <>->+>+<+ <>->+>+<- <>->+><<+ <>->+><<-
<><+->++> <><+->+<+ <><+->+<- <><+->+<> <><+->-+>
<><+->-<+ <><+->-<- <><+->-<> <><+<>+<+ <><+<>+<-
<><+<>+<> <><+<><+> <><+<><-> <><+<><<+ <><+<><<-
<><+<><<> <><-<+<+> <><-<+<-> <><-<>+<+ <><-<>+<-
<><-<>+<> <><-<><+> <><-<><-> <><-<><<+ <><-<><<-
<><-<><<> <><><+<+> <><><+<-> <><><-<+> <><><-<->
""".split()]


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
    n = int(case[0])
    if case in TABLES or case == "7X":
        facts.append((n - 4, n - 3, -1 if case[1] == '-' else 1))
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
    if case == "7X":
        sides.extend((2, 2, -2, -2))
    children = []
    parents = list(roots)
    if case == "7X":
        parents.extend(range(len(sides) - 4, len(sides)))
    for i, d in product(parents, R):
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
    extra = int(case == "7X")
    f, e = sampling(sides, returns, children, witnesses, sink=selected, extra=extra)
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
    rows = range(len(sides) + len(witnesses) + extra)
    fresh = 4 * len(rows) * len(sides)
    classes = {i: {i: 0} for i in roots}
    if extra:
        point = len(rows) - 1
        base = len(roots) + len(edges)
        for k in range(4):
            j = base + k
            f.append([e(point, j, R[k % 2])])
            choices = classes[j] = {}
            for i in roots:
                if sides[i] == sides[j]:
                    fresh += 1
                    choices[i] = fresh
            f.append(list(choices.values()))
        for row in VECTORS:
            f.append([-e(point, i, d) for i, d in enumerate(row)])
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
    if case in TABLES:
        deny = []
        for i, j in product(roots, repeat=2):
            if i != j and sides[i] == sides[j]:
                for k, d in enumerate((*R, sides[j])):
                    if not int(TABLES[case][i][j]) & (1 << k):
                        deny.append(e(i, j, d))
        f.append(deny)
    return f


if __name__ == '__main__':
    with gzip.open(Path(__file__).with_suffix('.json.gz'), 'rt') as handle:
        tests = json.load(handle)
    for case in CASES:
        use, indices, hints = tests[case]
        f = problem(case, Selection(indices), use)
        if not replay([f.kept[i] for i in indices], hints):
            raise ValueError("Invalid proof")
        print(case, len(use), f.count, len(indices), len(hints))
