"""A five-vertex path and four single-edge components."""

import gzip
from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import R, bad, replay, sampling
from traces import Selection


def problem(sink=None):
    sides = [2, -2, 2, -2, 2] + [2, -2] * 4
    roots = range(13)
    isolated = [(i, i + 1) for i in (5, 7, 9, 11)]
    outer = [(0, 1), (4, 3)] + isolated
    edges = [(i, i + 1) for i in range(4)] + isolated
    members = [[i] for i in roots]
    joint = []
    for i, j in outer:
        a, b = len(sides), len(sides) + 1
        sides.extend([2, -2])
        members[i].append(a)
        members[j].append(b)
        joint.extend([(i, j, 1), (a, j, -1), (a, b, 1), (i, b, -1)])

    returns = []
    witnesses = []
    for i, j in edges:
        h, l = (i, j) if sides[i] == 2 else (j, i)
        w = len(sides)
        sides.append(0)
        returns.append((h, l, w, 0))
        for x, a, b in product((h, l), R, R):
            witnesses.append((x, w, a, b))
    for i, j in combinations(roots, 2):
        if (i, j) not in edges and sides[i] != sides[j]:
            for a, b in product(R, R):
                witnesses.append((i, j, a, b))

    f, e = sampling(sides, returns, [], witnesses, sink=sink)
    cols = range(len(sides))
    rows = range(len(sides) + len(witnesses))
    for i, j in product(roots, repeat=2):
        for a, b in product(members[i], members[j]):
            if i == j:
                f.append([e(a, b, sides[b])])
            elif sides[i] != sides[j]:
                hit = (i, j) in edges or (j, i) in edges
                f.append([(-1 if hit else 1) * e(a, b, sides[b])])
    for h, l, w, d in returns:
        for a in members[h] + members[l]:
            f.append([e(a, w, sides[a])])
    for i, j in outer:
        for a, b, k, d, r in product(members[i], members[j], rows, R, R):
            f.append([-e(k, a, d), -e(k, b, r)])

    for i, j, b, d in [(0, 1, 1, 1), (4, 3, 2, -1)]:
        w = returns[b][2]
        for a in members[i]:
            f.append([e(a, 2, 2)])
            f.append([e(2, a, 2)])
            f.append([e(a, w, 2)])
        for a in members[j]:
            f.append([e(2, a, d)])
            f.append([e(a, 2, -d)])
        for a in members[4 - i]:
            f.append([-e(a, w, 2)])
            f.append([-e(a, w, -2)])
        for a in members[4 - j]:
            f.append([e(a, w, 2)])
    for a, b in product(members[1], members[3]):
        f.append([e(a, b, 1)])
        f.append([e(b, a, -1)])
    for i, j, d in joint:
        for a, b, c in bad:
            if a == d:
                for k in cols:
                    f.append([-e(j, k, b), -e(i, k, c)])
            if b == d:
                for k in rows:
                    f.append([-e(k, i, a), -e(k, j, c)])
    return f


if __name__ == "__main__":
    with gzip.open(HERE / "pathfour.json.gz", "rt") as handle:
        ids, proof = json.load(handle)
    f = problem(Selection(ids))
    if not replay([f.kept[i] for i in ids], proof):
        raise ValueError("Invalid proof")
    print(f.count, len(ids), len(proof))
