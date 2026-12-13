"""With no two consecutive ordered mixed hits, both ends are cyclic tripartite."""

import gzip
import json
import sys
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import A, R, bad, legal, replay

CASES = ("equal", "opposite", "oneway", "twins")


def problem(case, indices=None):
    ends = [2] * (3 if case == "twins" else 2)
    children = []
    returns = []

    def child(i, d):
        j = len(ends)
        ends.extend([-ends[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if ends[i] == 2 else (j, i, j + 1, -d))
        return j

    known = []
    if case != "twins":
        known.append((0, child(0, 1), 1))
    if case in ("equal", "opposite"):
        d = 1 if case == "equal" else -1
        known.append((1, child(1, d), d))
    start = 0
    for _ in range(2):
        stop = len(ends)
        for i in range(start, stop):
            if ends[i]:
                for a in R:
                    if not any(x == i and d == a for x, _, d in children):
                        child(i, a)
        start = stop
    n = len(ends)
    V = range(n)
    U = range(stop)
    G = [i for i in V if ends[i]]
    extra = []
    if case in ("equal", "opposite"):
        for h, l, w, _ in returns:
            if w in U:
                for j in (h, l):
                    for a, b in product(R, repeat=2):
                        extra.append((w, j, a, b))
    rows = range(n + len(extra))

    def cols(i):
        return V if i < n else U

    wanted = None if indices is None else set(indices)
    clauses = []
    count = 0

    def add(*c):
        nonlocal count
        if wanted is None or count in wanted:
            clauses.append(c)
        count += 1

    def e(i, j, d):
        return 1 + 4 * (i * n + j) + A.index(d)

    def active(i, d):
        return 1 + 4 * n * len(rows) + 2 * i + R.index(d)

    for i in rows:
        for j in cols(i):
            r = [e(i, j, d) for d in A]
            add(*r)
            for a, b in combinations(r, 2):
                add(-a, -b)
            if ends[j]:
                add(-e(i, j, -ends[j]))
            if i == j:
                add(e(i, j, 2), e(i, j, -2))
            for k in cols(i):
                for a, b, c in bad:
                    add(-e(i, j, a), -e(j, k, b), -e(i, k, c))

    for i, j, d in known:
        add(e(i, j, d))
    for i in G:
        opp = [j for j in G if ends[j] != ends[i]]
        if case == "oneway":
            add(-active(i, 1), -active(i, -1))
            for j in opp:
                for d in R:
                    add(-e(i, j, d), active(i, d))
                    for a in R:
                        add(-e(i, j, d), -active(j, a))
        elif case == "twins":
            for j in opp:
                add(e(i, j, ends[j]), e(j, i, ends[i]))
        else:
            for j, k in product(opp, repeat=2):
                add(e(i, j, ends[j]), e(k, i, ends[i]))
        for j in G:
            if ends[j] != ends[i]:
                continue
            m = e(i, j, ends[i])
            r = e(j, i, ends[i])
            if case == "oneway":
                add(m, -r, active(i, 1), active(i, -1))
                for a in R:
                    add(-active(i, a), -active(j, a), m)
                    add(-active(i, a), -active(j, -a), -m)
            if case == "twins" and ends[i] == 2:
                add(-m, r)

    def joint(i, j, d):
        for a, b, c in bad:
            if a == d:
                for k in V:
                    add(-e(j, k, b), -e(i, k, c))
            if b == d:
                for k in rows if i in U and j in U else V:
                    add(-e(k, i, a), -e(k, j, c))

    for h, l, w, d in returns:
        joint(h, l, d)
        joint(h, w, 2)
        joint(w, l, 2)
        for i in rows if w in U else V:
            for j in cols(i):
                if ends[j]:
                    for a in R:
                        add(-e(i, w, a), -e(i, j, a), e(j, w, -ends[j]))
        for i, j, a in children:
            add(-e(i, w, a), e(j, w, -ends[j]))
        for x, y, z in permutations((h, l, w)):
            for i in rows if w in U else V:
                for j in cols(i):
                    for a in R:
                        add(
                            -e(i, x, a),
                            -e(i, z, -a),
                            -e(j, y, -a),
                            -e(j, z, a),
                            e(i, j, a),
                        )
    for k, (i, j, a, b) in enumerate(extra, n):
        guard = [] if a == b else [e(i, j, d) for d in A if not legal(d, b, a)]
        for q in U:
            for r, s, c in bad:
                if a == r:
                    add(*guard, -e(k, q, s), -e(i, q, c))
                if b == r:
                    add(*guard, -e(k, q, s), -e(j, q, c))

    if case == "equal":
        add(-e(0, 1, 2))
    if case == "opposite":
        add(e(0, 1, 2))
    if case == "oneway":
        add(-e(0, 1, 2))
        add(e(1, 0, 2))
    if case == "twins":
        add(e(0, 1, 2))
        add(e(1, 2, 2))
        add(e(0, 2, 1))
    return count, clauses


if __name__ == "__main__":
    with gzip.open(HERE / "colour.json.gz", "rt") as handle:
        cert = json.load(handle)
    for case in CASES:
        indices, hints = cert[case]
        count, clauses = problem(case, indices)
        if not replay(clauses, hints):
            raise ValueError(f"invalid certificate for {case}")
        print(case, count, len(clauses), len(hints))
