"""End profiles for a path and an isolated edge."""
from itertools import product

from islands import TABLES, VECTORS
from short import A, R, bad, comparisons, generic, profiles, tree, witnesses


def instance(case):
    n = int(case[0])
    sign = -1 if case[1] == '-' else 1
    side, edges, signed, adjacent, comparable = tree(n, False, sign)
    side += (2, -2)
    edges.append((n, n + 1))
    adjacent.extend([{n + 1}, {n}])
    comparable.extend([{n}, {n + 1}])
    return side, edges, signed, adjacent, comparable


def check(case, table):
    data = instance(case)
    side, edges, signed, adjacent, comparable = data
    vectors = set(VECTORS)
    vertices = range(len(side))
    choices = {}
    for i, j in product(vertices, repeat=2):
        if i == j:
            labels = (side[j],)
        elif side[i] == side[j]:
            labels = tuple(d for k, d in enumerate((*R, side[j]))
                           if int(table[i][j]) & (1 << k))
        elif j not in adjacent[i]:
            labels = (side[j],)
        elif (i, j) in signed:
            labels = (signed[i, j],)
        else:
            labels = R
        choices[i, j] = labels

    def possible(x):
        if any(d in R for d in x[-2]) and any(d in R for d in x[-1]):
            return False
        if case == "7X" and not all(y in vectors for y in product(*x)):
            return False
        for i, j in product(vertices, repeat=2):
            if side[i] != side[j] or side[j] in choices[i, j]:
                continue
            for u, v in product(x[i], x[j]):
                if all((u, d, v) in bad for d in choices[i, j]):
                    return False
        for i, j in edges:
            if side[i] in x[i] and side[j] in x[j]:
                blocked = {k for a in (i, j) for k in vertices
                           if side[k] == side[a] and choices[k, a] == (side[a],)}
                if all(any(d in x[k] for k in blocked) for d in R):
                    return False
        return True

    def candidate(i, x):
        return (generic(i, x, *data)
                and all(x[j] == (side[j],) for j in comparable[i])
                and all(any(d in x[j] for d in choices[i, j]) for j in vertices))

    rows = [x for x in profiles(*data) if possible(x)]
    end = [sum(1 << i for i, x in enumerate(rows) if candidate(k, x))
           for k in vertices]
    pairs = comparisons(rows)
    hit = [sum(1 << i for i, x in enumerate(rows) if any(d in x[k] for d in R))
           for k in vertices]

    def supported(i, x):
        for k, s in enumerate(x):
            for d in s:
                if not pairs[d][i] & end[k] & live:
                    return False
        for h, l in edges:
            if side[h] < 0:
                h, l = l, h
            if side[h] in x[h] and side[l] in x[l]:
                if not any(all(pairs[d][i] & end[k] & live & hit[h if side[k] > 0 else l]
                               for k, s in enumerate(x) if d in s) for d in R):
                    return False
        return True

    live = (1 << len(rows)) - 1
    counts = []
    while True:
        counts.append(live.bit_count())
        if any(not (group & live) for group in end):
            print(case, *counts)
            return
        old_end = end.copy()
        for k in vertices:
            candidates = end[k] & live
            while candidates:
                bit = candidates & -candidates
                candidates -= bit
                i = bit.bit_length() - 1
                if not pairs[side[k]][i] & bit or not all(
                    any(d in choices[k, j] and end[j] & live & pairs[d][i]
                        for d in rows[i][j]) for j in vertices
                ):
                    end[k] &= ~bit
        old = live
        live = sum(1 << i for i, x in enumerate(rows)
                   if old & (1 << i) and supported(i, x))
        before = sum(m.bit_count() for d in A for m in pairs[d])
        for d in A:
            for i, mask in enumerate(pairs[d]):
                pairs[d][i] = mask & live if live & (1 << i) else 0
        witnesses(pairs)
        if (old == live and old_end == end
                and before == sum(m.bit_count() for d in A for m in pairs[d])):
            raise ValueError("Surviving profiles")


if __name__ == '__main__':
    check("7X", ["7" * 9] * 9)
    for case in TABLES:
        check(case, TABLES[case])
