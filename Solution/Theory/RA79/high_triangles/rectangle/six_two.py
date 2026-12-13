"""A path on six vertices and two isolated edges."""

import gzip
from itertools import combinations, product
import json
from pathlib import Path

from two_trees import Selection, replay, sampling
from short import A, R, bad, comparisons, witnesses

V = range(10)
SIDE = [2, -2] * 5
EDGES = [(i, i + 1) for i in range(5)] + [(6, 7), (8, 9)]
N = [{j for j in V if (i, j) in EDGES or (j, i) in EDGES} for i in V]
CMP = [{j for j in V if N[i] <= N[j] or N[j] <= N[i]} for i in V]
PINS = [(0, 1, 2, 3), (5, 4, 3, 2)]
CASES = ("++", "+-", "+<", "+>", "<>")
COLUMNS = (*V, 15, 16)


def decode(word):
    return tuple(A["+-<>".index(c)] for c in word)


def labels(i, j):
    if j in CMP[i]:
        return (SIDE[j],)
    if SIDE[i] != SIDE[j] and j not in N[i]:
        return (SIDE[j],)
    fixed = {
        (2, 1): 1,
        (2, 3): -1,
        (4, 3): 1,
        (1, 2): -1,
        (3, 2): 1,
        (3, 4): -1,
        (1, 3): 1,
        (4, 2): -1,
    }
    if (i, j) in fixed:
        return (fixed[i, j],)
    if j in N[i] or (i, j) in ((1, 5), (4, 0)):
        return R
    if (j, i) in fixed:
        return (-fixed[j, i], SIDE[j])
    return (*R, SIDE[j])


def problem(case, words, sink=None):
    # First test the label table itself, then use it for the projections.
    sides = SIDE + [0] * 7
    returns = []
    tests = []
    for w, (i, j) in enumerate(EDGES, 10):
        h, l = (i, j) if SIDE[i] == 2 else (j, i)
        returns.append((h, l, w, 0))
        tests.extend((p, w, a, b) for p, a, b in product((h, l), R, R))
    for i, j in combinations(V, 2):
        if SIDE[i] != SIDE[j] and j not in N[i]:
            tests.extend((i, j, a, b) for a, b in product(R, R))

    # Four actual targets of x and additional ordinary witnesses.
    extra = []
    if case:
        sides.extend((2, 2, -2, -2))
        extra = list(product(range(17), R, R))
    n = len(sides)
    x = n + len(tests)
    rows = range(x + int(bool(case)) + len(extra))
    f, e = sampling(sides, returns, [], tests, extra=len(rows) - x, sink=sink)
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
        for p in (i, j):
            f.append([e(p, 10 + min(j, k), SIDE[p])])
        f.append([e(j, 12, SIDE[k])])
        for d in R:
            for a, b, r in ((j, k, -d), (k, l, -d), (l, k, d), (j, l, d)):
                f.append([-e(k, j, d), e(a, b, r)])
    for i, j in ((0, 1), (5, 4), (6, 7), (8, 9)):
        for p in rows:
            f.append([e(p, i, SIDE[i]), e(p, j, SIDE[j])])
    if not case:
        f.append([e(i, j, d) for i, j, d in product(V, V, A) if d not in labels(i, j)])
        return f

    for p, (i, a, b) in enumerate(extra, x + 1):
        # Only demand this witness if x -> i makes the triangle legal.
        guard = [e(x, i, d) for d in A if (d, b, a) in bad]
        for j, r in ((x, a), (i, b)):
            for u, v, w in bad:
                if u == r:
                    for k in range(n):
                        f.append(guard + [-e(j, k, w), -e(p, k, v)])

    choices = {i: [(i, [])] for i in V}
    fresh = 4 * n * len(rows)
    for j in range(17, 21):
        f.append([e(x, j, R[(j - 17) % 2])])
        choices[j] = []
        for i in V:
            if SIDE[i] == sides[j]:
                fresh += 1
                choices[j].append((i, [-fresh]))
        f.append([-prefix[0] for i, prefix in choices[j]])
    for i, j in product(choices, repeat=2):
        for (a, u), (b, v) in product(choices[i], choices[j]):
            for d in A:
                if d not in labels(a, b):
                    f.append(u + v + [-e(i, j, d)])
            if b in N[a] and min(len(N[a]), len(N[b])) == 1:
                for p in rows:
                    f.append(u + v + [e(p, i, SIDE[a]), e(p, j, SIDE[b])])
    for j in range(17, 21):
        for i, prefix in choices[j]:
            if i in (1, 4):
                f.append(prefix + [e(j, 12, -SIDE[i])])
            if i in (0, 5):
                f.append(prefix + [e(j, 12, d) for d in R])
            for w, group in [
                (10, (0, 1)),
                (11, (0, 1)),
                (13, (4, 5)),
                (14, (4, 5)),
                (15, (6, 7)),
                (16, (8, 9)),
            ]:
                if i in group:
                    f.append(prefix + [e(j, w, SIDE[i])])

    a, b = decode(case)
    f.append([e(15, 16, a)])
    f.append([e(16, 15, b)])
    for word in words:
        if len(word) != len(COLUMNS):
            raise ValueError("Wrong vector length")
        f.append([-e(x, j, d) for j, d in zip(COLUMNS, decode(word))])
    return f


def profiles(words):
    vectors = [decode(word) for word in words]
    # Include every choice of one label from each of the first ten sets.
    rows = [()]
    for i in range(len(COLUMNS)):
        domain = (*R, SIDE[i]) if i in V else A
        options = [
            s for k in ((1, 2, 3) if i in V else (1,)) for s in combinations(domain, k)
        ]
        prefixes = {v[: i + 1] for v in vectors}
        rows = [
            x + (s,)
            for x in rows
            for s in options
            if all(y in prefixes for y in product(*x, s))
        ]

    def valid(x):
        for b, d in product((2, -2), R):
            if not any(d in x[i] for i in V if SIDE[i] == b):
                return False
        for i, j in EDGES:
            if SIDE[i] in x[i] and SIDE[j] in x[j]:
                if all(any(d in x[k] for k in CMP[i] | CMP[j]) for d in R):
                    return False
        return True

    def marks(x, i, j, k, l):
        if SIDE[j] not in x[j]:
            yield (SIDE[i],)
        if SIDE[i] not in x[i] and x[k] != (SIDE[k],):
            yield (SIDE[j],)
        for d in R:
            if all(d not in x[t] for t in (i, j, k)):
                yield (d,)

    return [
        x + y for x in rows if valid(x) for y in product(*(marks(x, *p) for p in PINS))
    ]


def generic(k, x):
    for i in V:
        if not any(d in x[i] for d in labels(k, i)):
            return False
        if i in CMP[k] or (SIDE[i] != SIDE[k] and i not in N[k]):
            if x[i] != (SIDE[i],):
                return False
        if i in N[k] and any(d not in labels(k, i) for d in x[i]):
            return False
    return all(
        k not in group or x[t] == (SIDE[k],)
        for t, group in enumerate(((6, 7), (8, 9), (0, 1), (4, 5)), 10)
    )


def check(words):
    rows = profiles(words)
    pairs = comparisons(rows)

    def select(test):
        return sum(1 << i for i, x in enumerate(rows) if test(x))

    end = [select(lambda x: generic(k, x)) for k in V]
    matching = {
        (t, b): select(lambda x: x[t] == (-b,))
        for t, b in product(range(10, 14), (2, -2))
    }

    def supported(i, x):
        for j in V:
            for d in x[j]:
                mask = pairs[d][i] & end[j]
                if d in R:
                    for t in range(10, 14):
                        if x[t] == (d,):
                            mask &= matching[t, SIDE[j]]
                if not mask:
                    return False
        return True

    live = (1 << len(rows)) - 1
    counts = []
    while all(end):
        counts.append(live.bit_count())
        reduced = sum(
            1 << i for i, x in enumerate(rows) if live & (1 << i) and supported(i, x)
        )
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
    return (*counts, live.bit_count())


if __name__ == "__main__":
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        proofs = json.load(handle)
    for case in ("", *CASES):
        words, ids, hints = proofs[case]
        f = problem(case, words, Selection(ids))
        if not replay([f.kept[i] for i in ids], hints):
            raise ValueError("Invalid certificate")
        counts = check(words) if case else ()
        print(
            case or "table",
            f.count,
            len(ids),
            len(hints),
            len(words),
            *counts,
            flush=True,
        )
