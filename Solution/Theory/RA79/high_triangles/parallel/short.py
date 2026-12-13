"""Exclude connected reduced trees with longest path on five to eight vertices."""
from functools import lru_cache
from itertools import combinations, product

from turns import A, R, bad


def tree(n, leaf, sign):
    # Normalize the first two internal steps to positive in path order.
    # No sign is imposed on the middle step of an eight-vertex path.
    side = tuple(2 * (-1)**i for i in range(n)) + ((2,) if leaf else ())
    edges = [(i, i + 1) for i in range(n - 1)]
    if leaf:
        edges.append((3, n))
    signed = {(1, 2): 1, (2, 3): 1, (n-4, n-3): sign, (n-3, n-2): sign}
    signed.update({(j, i): -d for (i, j), d in list(signed.items())})
    adjacent = [set() for _ in side]
    for i, j in edges:
        adjacent[i].add(j)
        adjacent[j].add(i)
    comparable = [{j for j, t in enumerate(adjacent) if s <= t or t <= s}
                  for s in adjacent]
    return side, edges, signed, adjacent, comparable


def profiles(side, edges, signed, adjacent, comparable):
    def local(i, j, s, t):
        return all(d == -r and signed.get((i, j), d) == d
                   for d in s for r in t if d in R and r in R)

    def possible(x):
        for i, j in edges:
            if i >= len(x) or j >= len(x):
                continue
            if side[i] in x[i] and side[j] in x[j]:
                blocked = comparable[i] | comparable[j]
                if all(any(k < len(x) and d in x[k] for k in blocked) for d in R):
                    return False
        return True

    rows = [()]
    for i, b in enumerate(side):
        sets = [t for k in (1, 2, 3) for t in combinations((*R, b), k)]
        rows = [x + (s,) for x in rows for s in sets
                if all(local(i, j, s, x[j]) for j in adjacent[i] if j < i)
                and possible(x + (s,))]
        if b not in side[i+1:]:
            rows = [x for x in rows if all(any(d in s for a, s in zip(side, x) if a == b)
                                           for d in R)]
    return rows


def generic(k, x, side, edges, signed, adjacent, comparable):
    for j, s in enumerate(x):
        if j in comparable[k] and side[j] not in s:
            return False
        if side[k] != side[j]:
            if (j in adjacent[k]) == (side[j] in s):
                return False
            if (k, j) in signed and s != (signed[k, j],):
                return False
    return True


@lru_cache(None)
def compatible(d, s, t):
    return (all(any((d, b, a) not in bad for b in t) for a in s)
            and all(any((d, b, a) not in bad for a in s) for b in t))


def comparisons(rows):
    # Bit j represents row j. The sets for distinct values of a coordinate
    # are disjoint, so their union can also be computed by addition.
    masks = {}
    for j, x in enumerate(rows):
        for i, s in enumerate(x):
            masks[i, s] = masks.get((i, s), 0) | (1 << j)
    allowed = {(d, i, s): sum(mask for (k, t), mask in masks.items()
                              if k == i and compatible(d, s, t))
               for i, s in masks for d in A}

    def neighbours(x, d):
        mask = (1 << len(rows)) - 1
        for i, s in enumerate(x):
            mask &= allowed[d, i, s]
        return mask

    return {d: [neighbours(x, d) for x in rows] for d in A}


def witnesses(pairs):
    for a, b in product(A, repeat=2):
        labels = [d for d in A if (d, b, a) not in bad]
        for i, candidates in enumerate(pairs[a]):
            needed = 0
            for d in labels:
                needed |= pairs[d][i]
            # Remove from 'needed' every endpoint for which a witness
            # with labels a,b is still possible.
            while candidates and needed:
                bit = candidates & -candidates
                candidates -= bit
                needed &= ~pairs[-b][bit.bit_length() - 1]
            for d in labels:
                pairs[d][i] &= ~needed


def check(n, leaf, sign):
    data = tree(n, leaf, sign)
    rows = profiles(*data)
    end = [sum(1 << i for i, x in enumerate(rows) if generic(j, x, *data))
           for j in range(len(data[0]))]
    pairs = comparisons(rows)
    live = (1 << len(rows)) - 1
    counts = []
    while True:
        counts.append(live.bit_count())
        if any(not (group & live) for group in end):
            print(n, int(leaf), sign, *counts)
            return
        old = live
        live = sum(1 << i for i, x in enumerate(rows) if old & (1 << i)
                   and all(pairs[d][i] & end[j] & old
                           for j, s in enumerate(x) for d in s))
        before = sum(m.bit_count() for d in A for m in pairs[d])
        for d in A:
            for i, mask in enumerate(pairs[d]):
                pairs[d][i] = mask & live if live & (1 << i) else 0
        witnesses(pairs)
        if old == live and before == sum(m.bit_count() for d in A for m in pairs[d]):
            raise ValueError("Surviving profiles")


if __name__ == "__main__":
    for length in (5, 6):
        check(length, False, 1)
    for length, extra, direction in product((7, 8), (False, True), R):
        check(length, extra, direction)
