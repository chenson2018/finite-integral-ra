"""Ordinary profiles for two five-vertex paths with opposite leaf ends."""

import gzip
from itertools import combinations, product, permutations
import json
from pathlib import Path

from two_trees import Selection, problem, replay
from short import A, R, bad, comparisons, compatible

HERE = Path(__file__).resolve().parent
MATRICES = (
    "+-->-++>+->-+-<-<<+-",
    "+-->-++>+->-+-<-<<++",
    "+->+-++>+->-<-<--<++",
    "-<+-+-->>->+-+<++<--",
    "-<+-+-->>+>+-+<++<--",
    "+->+-++>+->-<-<+-<++",
    "<++->-->-+>+-+<++<--",
    "<++->+->-+>+-+<++<--",
)
TABLES = [tuple(A["+-<>".index(c)] for c in m) for m in MATRICES]


def projection():
    with gzip.open(HERE / "paired_paths.json.gz", "rt") as handle:
        use, ids, hints = json.load(handle)
    f, n = problem("55d1", Selection(ids), use)

    def e(i, j, d):
        return 1 + 4 * (i * n + j) + A.index(d)

    f.append([e(7, 6, 1)])
    for t in TABLES:
        f.append(
            [-e(i, j, d) for (i, j), d in zip(permutations((30, 23, 24, 27, 28), 2), t)]
        )
    if not replay([f.kept[i] for i in ids], hints):
        raise ValueError("Invalid certificate")
    print(len(use), f.count, len(ids), len(hints))


def check(table=None):
    extra = table is not None
    side = (2, -2, 2, -2, 2, -2, 2, -2, 2, -2) + (2, -2) * extra
    classes = range(len(side))
    starts = (0, 5)
    edges = [(i, i + 1) for p in starts for i in range(p, p + 4)] + [(10, 11)] * extra
    adj = [set() for _ in side]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    comp = [
        {j for j in classes if adj[i] <= adj[j] or adj[j] <= adj[i]} for i in classes
    ]
    fixed = {
        (p + i, p + j): d
        for p in starts
        for i, j, d in ((2, 1, 1), (2, 3, -1), (1, 3, 1))
    }
    fixed.update({(j, i): -d for (i, j), d in list(fixed.items())})
    # A separator column specifies a leaf, its neighbour, and the centre if present.
    marks = [(10, 11, None)] * extra + [(0, 1, 2), (4, 3, 2), (5, 6, 7), (9, 8, 7)]
    known = [{} for _ in side]
    for t, (a, b, c) in enumerate(marks):
        known[a][t] = side[a]
        known[b][t] = side[b]
        if c is not None:
            known[2 * c - b][t] = side[c]

    def extends(x):
        i = len(x) - 1
        for j in range(i):
            if (i, j) in fixed:
                if any((d, fixed[i, j], r) in bad for d, r in product(x[i], x[j])):
                    return False
            elif (
                j in adj[i] and any(d in x[i] for d in R) and any(r in x[j] for r in R)
            ):
                return False
        for a, b in edges:
            if b > i or side[a] not in x[a] or side[b] not in x[b]:
                continue
            if all(any(k <= i and d in x[k] for k in comp[a] | comp[b]) for d in R):
                return False
        return True

    def options(x, a, b, c):
        if side[b] not in x[b]:
            yield side[a]
        if side[a] not in x[a] and (c is None or x[c] != (side[c],)):
            yield side[b]
        for d in R:
            if d not in x[a] and d not in x[b] and (c is None or d not in x[c]):
                yield d

    # Generate the sets of labels to each class before assigning marks.
    base = [()]
    for b in side:
        sets = [s for k in range(1, 4) for s in combinations((*R, b), k)]
        base = [x + (s,) for x in base for s in sets if extends(x + (s,))]
    base = [
        x
        for x in base
        if all(
            any(side[i] == b and d in x[i] for i in classes)
            for b, d in product((2, -2), R)
        )
    ]
    allowed = None
    if extra:
        allowed = {
            u
            for u in product(A, repeat=5)
            if all(
                (u[i], d, u[j]) not in bad
                for (i, j), d in zip(permutations(range(5), 2), table)
            )
        }
    rows = [
        x + tuple((d,) for d in v)
        for x in base
        for v in product(*(options(x, *s) for s in marks))
        if allowed is None or v in allowed
    ]
    n = len(side)

    def generic(x, k):
        for i in classes:
            if i in comp[k] or (side[i] != side[k] and i not in adj[k]):
                if x[i] != (side[i],):
                    return False
            elif i in adj[k] and side[i] in x[i]:
                return False
            if (k, i) in fixed and x[i] != (fixed[k, i],):
                return False
        return all(x[n + t] == (d,) for t, d in known[k].items())

    # Restrict possible generic profiles using only comparisons to probes.
    groups = [[x for x in rows if generic(x, k)] for k in classes]
    pool = list(dict.fromkeys(x for g in groups for x in g))
    bits = {x: 1 << i for i, x in enumerate(pool)}
    masks = {}
    for y in pool:
        for i, s in enumerate(y):
            masks[i, s] = masks.get((i, s), 0) | bits[y]
    labels = {(i, s) for x in rows for i, s in enumerate(x)}
    accept = {
        (i, s, d): sum(
            v for (j, t), v in masks.items() if i == j and compatible(d, s, t)
        )
        for i, s in labels
        for d in A
    }

    def supported(x, reachable, groups, masks):
        for d in A:
            options = reachable(d)
            for b in (2, -2):
                ends = options
                if d in R:
                    for i in range(n, len(x)):
                        if x[i] == (d,):
                            ends &= masks.get((i, (-b,)), 0)
                if any(
                    not (ends & groups[k])
                    for k in classes
                    if side[k] == b and d in x[k]
                ):
                    return False
        return True

    def initial(x):
        def reach(d):
            out = -1
            for i, s in enumerate(x):
                out &= accept[i, s, d]
            return out

        return supported(x, reach, live, masks)

    while True:
        live = [sum(bits[x] for x in g) for g in groups]
        smaller = [[x for x in g if initial(x)] for g in groups]
        if smaller == groups:
            break
        groups = smaller
    reduced = [x for x in rows if initial(x)]
    # Repeat on the smaller list, now requiring ordinary witnesses too.
    links = comparisons(reduced)
    num = {x: 1 << i for i, x in enumerate(reduced)}
    live = [sum(num.get(x, 0) for x in g) for g in groups]
    blue_masks = {
        (i, (b,)): sum(num[x] for x in reduced if x[i] == (b,))
        for i in range(n, n + len(marks))
        for b in (2, -2)
    }

    def keep(i, x):
        return supported(x, lambda d: links[d][i], live, blue_masks)

    counts = []
    while True:
        counts.append(sum(v.bit_count() for d in A for v in links[d]))
        if not counts[-1]:
            break
        if len(counts) > 1 and counts[-1] == counts[-2]:
            raise ValueError("Unresolved")
        good = sum(num[x] for i, x in enumerate(reduced) if keep(i, x))
        for i, x in enumerate(reduced):
            for d in A:
                links[d][i] &= good if good & num[x] else 0
        for a, b in product(A, repeat=2):
            needs = [d for d in A if (d, b, a) not in bad]
            for i, candidates in enumerate(links[a]):
                targets = 0
                for d in needs:
                    targets |= links[d][i]
                while candidates and targets:
                    p = candidates & -candidates
                    candidates -= p
                    targets &= ~links[-b][p.bit_length() - 1]
                for d in needs:
                    links[d][i] &= ~targets
    print(len(rows), len(reduced), *counts, flush=True)


if __name__ == "__main__":
    projection()
    check()
    # Reverse red along both paths and exchange paths with blue reversal.
    covered = set()
    for table in TABLES[:2]:
        check(table)
        entries = dict(zip(permutations(range(5), 2), table))
        for reverse in range(4):
            order = [0] + [1 + (k ^ reverse) for k in range(4)]
            covered.add(
                tuple(
                    -d if abs(d) & reverse else d
                    for d in (entries[i, j] for i, j in permutations(order, 2))
                )
            )
    if set(TABLES) != covered:
        raise ValueError("Missing separator matrices")
