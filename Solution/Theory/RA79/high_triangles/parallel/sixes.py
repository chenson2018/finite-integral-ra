"""Two six-vertex paths cannot constitute the reduced graph."""
import gzip
from itertools import combinations, product
import json
from pathlib import Path

from short import comparisons, witnesses
from traces import Selection
from turns import A, R, bad, replay, sampling

V = range(12)
SIDE = [2, -2] * 6
EDGES = [(i, i + 1) for i in range(11) if i != 5]
PINS = [(0, 1, 2, 3), (5, 4, 3, 2), (6, 7, 8, 9), (11, 10, 9, 8)]
N = [{j for j in V if (i, j) in EDGES or (j, i) in EDGES} for i in V]
CMP = [{j for j in V if N[i] <= N[j] or N[j] <= N[i]} for i in V]
# Within and across components for the first six rows. The two paths are interchangeable.
WITHIN = ["< +- < > < >", "+- > - + < +", "< + < - < >",
          "< > + > - >", "- > - + < +-", "< > < > +- >"]
ACROSS = ["+ > + > - >", "< -> < > < >", "+< > + > - >",
          "< + < - < ->", "< > < > +< >", "< + < - < -"]


def entry(i, j):
    row = WITHIN if i // 6 == j // 6 else ACROSS
    return tuple(A["+-<>".index(c)] for c in row[i % 6].split()[j % 6])


def problem(sink, use=None):
    sides = SIDE + [0] * len(EDGES)
    returns = []
    witnesses = []
    sep = {}
    for w, (i, j) in enumerate(EDGES, 12):
        h, l = (i, j) if SIDE[i] == 2 else (j, i)
        returns.append((h, l, w, 0))
        sep[i, j] = sep[j, i] = w
        witnesses.extend((x, w, a, b) for x, a, b in product((h, l), R, R))
    for i, j in combinations(V, 2):
        if SIDE[i] != SIDE[j] and j not in N[i]:
            witnesses.extend((i, j, a, b) for a, b in product(R, repeat=2))
    if use is not None:
        witnesses = [witnesses[i] for i in use]
    f, e = sampling(sides, returns, [], witnesses, sink=sink)
    for h, l, w, _ in returns:
        f.append([e(h, w, 2)])
        f.append([e(l, w, -2)])
    for i, j in product(V, repeat=2):
        if j in CMP[i]:
            f.append([e(i, j, SIDE[j])])
        if SIDE[i] != SIDE[j]:
            f.append([(-1 if j in N[i] else 1) * e(i, j, SIDE[j])])
    f.append([e(2, 1, 1)])
    for i, j, k, l in PINS:
        for u in (i, j):
            f.append([e(u, sep[j, k], SIDE[u])])
        f.append([e(j, sep[k, l], SIDE[k])])
        for d in R:
            for a, b, r in ((j, k, -d), (k, l, -d), (l, k, d), (j, l, d)):
                f.append([-e(k, j, d), e(a, b, r)])
        for z, d, r in product(range(len(sides)), R, R):
            f.append([-e(z, i, d), -e(z, j, r)])
    f.append([e(i, j, d) for i, j, d in product(V, V, A) if d not in entry(i, j)])
    return f


def local(i, j, s, t):
    if j in N[i] and min(len(N[i]), len(N[j])) == 1:
        return not (any(d in s for d in R) and any(d in t for d in R))
    return all(any((a, d, b) not in bad for d in entry(i, j)) and
               any((b, d, a) not in bad for d in entry(j, i))
               for a in s for b in t)


def possible(x):
    for i, j in EDGES:
        if j < len(x) and SIDE[i] in x[i] and SIDE[j] in x[j]:
            blocked = CMP[i] | CMP[j]
            if all(any(k < len(x) and d in x[k] for k in blocked) for d in R):
                return False
    return True


def marks(x, i, j, k, l):
    # Separator of k,j. Every i,j has the mark for its own end.
    if SIDE[j] not in x[j]:
        yield (SIDE[i],)
    if SIDE[i] not in x[i] and any(d in x[k] for d in R):
        yield (SIDE[j],)
    for d in R:
        if all(d not in x[a] for a in (i, j, k)):
            yield (d,)


def profiles():
    rows = [()]
    for i, b in enumerate(SIDE):
        sets = [t for k in (1, 2, 3) for t in combinations((*R, b), k)]
        rows = [x + (s,) for x in rows for s in sets
                if all(local(i, j, s, t) for j, t in enumerate(x))
                and possible(x + (s,))]
        if b not in SIDE[i+1:]:
            rows = [x for x in rows if all(any(d in s for a, s in zip(SIDE, x) if a == b)
                                           for d in R)]
    return [x + y for x in rows for y in product(*(marks(x, *p) for p in PINS))]


def generic(k, x):
    for j in V:
        if not any(d in x[j] for d in entry(k, j)):
            return False
        if j in CMP[k] or (SIDE[j] != SIDE[k] and j not in N[k]):
            if x[j] != (SIDE[j],):
                return False
        if j in N[k] and any(d not in entry(k, j) for d in x[j]):
            return False
    return all(k not in (p[0], p[1]) or x[t] == (SIDE[k],)
               for t, p in enumerate(PINS, 12))


def check():
    rows = profiles()
    pairs = comparisons(rows)

    def select(test):
        return sum(1 << i for i, x in enumerate(rows) if test(x))

    end = [select(lambda x: generic(k, x)) for k in V]
    matching = {(t, b): select(lambda x: x[t] == (-b,))
                for t, b in product(range(12, 16), (2, -2))}

    def supported(i, x):
        for j in V:
            for d in x[j]:
                mask = pairs[d][i] & end[j]
                if d in R:
                    for t in range(12, 16):
                        if x[t] == (d,):
                            mask &= matching[t, SIDE[j]]
                if not mask:
                    return False
        return True

    live = (1 << len(rows)) - 1
    counts = []
    while all(end):
        counts.append(live.bit_count())
        reduced = sum(1 << i for i, x in enumerate(rows)
                      if live & (1 << i) and supported(i, x))
        end = [mask & reduced for mask in end]
        for d in A:
            for i, mask in enumerate(pairs[d]):
                pairs[d][i] = mask & reduced if reduced & (1 << i) else 0
        if reduced == live:
            before = sum(v.bit_count() for p in pairs.values() for v in p)
            witnesses(pairs)
            if before == sum(v.bit_count() for p in pairs.values() for v in p):
                raise ValueError("Surviving profiles")
        live = reduced
    print(*counts, live.bit_count())


if __name__ == "__main__":
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        use, ids, proof = json.load(handle)
    f = problem(Selection(ids), use)
    if not replay([f.kept[i] for i in ids], proof):
        raise ValueError("Invalid certificate")
    print(len(use), f.count, len(ids), len(proof))
    check()
