"""A five- or six-vertex path, alone or with one complete component."""

from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad


def mask(indices):
    return sum(1 << i for i in indices)


def indices(s):
    while s:
        t = s & -s
        yield t.bit_length() - 1
        s -= t


def check(n, extra):
    # Path vertices in order, then an optional isolated edge.
    side = [2 if i % 2 == 0 else -2 for i in range(n)] + [2, -2] * extra
    classes = range(len(side))
    graph = [(i, i + 1) for i in range(n - 1)] + [(n, n + 1)] * extra
    edges = [(i, j) if side[i] == 2 else (j, i) for i, j in graph]
    partners = [set() for i in classes]
    for i, j in edges:
        partners[i].add(j)
        partners[j].add(i)
    outer = [(i, j) for i, j in edges if min(len(partners[i]), len(partners[j])) == 1]
    # Possible red comparisons at the same end.
    possible = [{j for j in classes if side[j] == side[i]
                 and not (partners[i] <= partners[j] or partners[j] <= partners[i])}
                for i in classes]
    fixed = [(2, 1, 1), (2, 3, -1), (1, 3, 1)]
    if n == 6:
        fixed += [(4, 3, 1), (4, 2, -1)]

    def valid(x):
        def hit(i):
            return bool(x[i] & red)

        if any(hit(i) and hit(j) for i, j in outer):
            return False
        for i, j, d in fixed:
            if hit(i) and hit(j) and (-d in x[i] or d in x[j]):
                return False
        return all(any(b == side[i] and d in x[i] for i in classes)
                   for b, d in product((2, -2), R))

    def marks(x, h, l):
        # A outer edge uses a fixed separator. At other edges only
        # require a red mark if x can miss both endpoints.
        if 2 not in x[h]:
            yield -2
        if -2 not in x[l]:
            yield 2
        for d in R:
            if all(d not in x[j] or j in possible[h if side[j] == 2 else l]
                   for j in classes):
                yield d

    red = frozenset(R)
    options = [[frozenset(t) for k in range(1, 4) for t in combinations((*R, b), k)]
               for b in side]
    rows = []
    for x in product(*options):
        if valid(x) and all(any(marks(x, i, j)) for i, j in edges if (i, j) not in outer):
            rows.extend((x, m) for m in product(*(marks(x, i, j) for i, j in outer)))

    size = len(rows)
    live = (1 << size) - 1

    def select(test):
        return mask((i for i, (x, m) in enumerate(rows) if test(x, m)))

    # Necessary conditions on a generic sample from class i.
    def generic(x, k):
        for j in classes:
            if j in partners[k]:
                if side[j] in x[j]:
                    return False
            elif j not in possible[k] and x[j] != {side[j]}:
                return False
        return True

    end = [select(lambda x, m: generic(x, k)) for k in classes]
    by_mark = {(k, d): select(lambda x, m: m[k] == d)
               for k, d in product(range(len(outer)), A)}

    # Compatibility of two masks at the same class.
    def compatible(s, t, d):
        return (all(any((d, b, a) not in bad for b in t) for a in s)
                and all(any((d, b, a) not in bad for a in s) for b in t))

    match = {}
    for k in classes:
        by_set = {s: select(lambda x, m: x[k] == s) for s in options[k]}
        for s, d in product(options[k], A):
            match[k, s, d] = sum(v for t, v in by_set.items() if compatible(s, t, d))

    def neighbours(x, m, d):
        candidates = live
        for k, s in enumerate(x):
            candidates &= match[k, s, d]
        for k, a in enumerate(m):
            for b in A:
                if (d, b, a) in bad:
                    candidates &= ~by_mark[k, b]
        return candidates

    links = {(i, d): neighbours(*row, d) for i, row in enumerate(rows) for d in A}

    def supported(i):
        x, m = rows[i]
        for k, s in enumerate(x):
            for d in s:
                candidates = links[i, d] & live & end[k]
                if d in R:
                    for r, a in enumerate(m):
                        if a == d:
                            candidates &= by_mark[r, -side[k]]
                if not candidates:
                    return False
        return True

    demands = {d: [(a, b) for a, b in product(A, A) if (d, b, a) not in bad] for d in A}
    counts = []
    while live:
        counts.append(live.bit_count())
        reduced = mask((i for i in indices(live) if supported(i)))
        changed = reduced != live
        live = reduced
        for i in indices(live):
            for d in A:
                keep = links[i, d] & live
                for j in indices(keep):
                    if any(not (links[i, a] & links[j, b] & live) for a, b in demands[d]):
                        keep ^= 1 << j
                if keep != links[i, d]:
                    changed = True
                    links[i, d] = keep
        if not changed:
            raise ValueError("Surviving rows")
    print(n, extra, counts + [0])


if __name__ == "__main__":
    for n, extra in product((5, 6), (0, 1)):
        check(n, extra)
