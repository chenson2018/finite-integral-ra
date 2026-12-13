"""Two components with longest paths of prescribed lengths."""

import gzip
from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from traces import Selection
from turns import R, bad, replay, sampling

CASES = (
    "55",
    "65",
    "75",
    "75d",
    "76",
    "77",
    "77d",
    "85",
    "86",
    "87",
    "88",
    "55d2",
    "661",
)


def problem(case, sink=None, use=None):
    extra = {"55d1": 1, "55d2": 2, "661": 1}.get(case, 0)
    n, m = map(int, case[:2])
    sides = [2 * (-1) ** i for i in range(n)]
    sides.extend((-2 if "d" in case else 2) * (-1) ** i for i in range(m))
    sides.extend([2, -2] * extra)
    roots = range(n + m + 2 * extra)
    edges = [(i, i + 1) for i in range(n + m - 1) if i + 1 != n]
    # The first four vertices from either end of each longest path.
    pins = [
        (0, 1, 2, 3),
        (n - 1, n - 2, n - 3, n - 4),
        (n, n + 1, n + 2, n + 3),
        (n + m - 1, n + m - 2, n + m - 3, n + m - 4),
    ]
    ext = [(n + m + 2 * i, n + m + 2 * i + 1) for i in range(extra)]
    edges.extend(ext)
    members = [[i] for i in roots]
    joint = []
    # Samples on leaf cells form a joint directed square, with repeats allowed.
    if case != "65":
        for i, j in [(a, b) for a, b, _, _ in pins] + ext:
            a, b = len(sides), len(sides) + 1
            sides.extend([sides[i], sides[j]])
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
    if n <= 6 and case != "661":
        for i, j in combinations(roots, 2):
            if (i, j) not in edges and sides[i] != sides[j]:
                for a, b in product(R, R):
                    witnesses.append((i, j, a, b))
    children = []
    # In this case use conditional companions at the four leaves instead.
    if case == "65":
        for i, j, _, _ in pins:
            for d in R:
                a = len(sides)
                sides.extend([sides[j], 0])
                members[j].append(a)
                children.append((i, a, d))
                returns.append((i, a, a + 1, d) if sides[i] == 2 else (a, i, a + 1, -d))
    if use is not None:
        witnesses = [witnesses[i] for i in use]
    f, e = sampling(sides, returns, children, witnesses, sink=sink)
    f.append([e(2, 1, 1)])
    for h, l, w, d in returns:
        f.append([e(h, w, 2)])
        f.append([e(l, w, -2)])
    for i, j in product(roots, repeat=2):
        for a, b in product(members[i], members[j]):
            if i == j:
                f.append([e(a, b, sides[b])])
            elif sides[i] != sides[j]:
                hit = (i, j) in edges or (j, i) in edges
                f.append([(-1 if hit else 1) * e(a, b, sides[b])])
    # Leaf independence, separation and the signed edges at the third vertex.
    for i, j, k, l in pins:
        for a in members[i]:
            f.append([e(a, k, sides[k])])
            f.append([e(k, a, sides[a])])
        for h, v, w, d in returns:
            if (h in members[i] and v in members[j]) or (
                v in members[i] and h in members[j]
            ):
                for a in members[i] + members[j]:
                    f.append([e(a, w, sides[a])])
        for d in R:
            for b in members[j]:
                f.append([-e(k, j, d), e(k, b, d)])
                f.append([-e(k, j, d), e(b, k, -d)])
            for a in members[l]:
                f.append([-e(k, j, d), e(k, a, -d)])
                f.append([-e(k, j, d), e(a, k, d)])
    # No ordinary point hits both sides of a selected square.
    for i, j in ext:
        for h, l, w, d in returns:
            if h == i and l == j:
                for a in members[i] + members[j]:
                    f.append([e(a, w, sides[a])])
        for a, b, k, d, r in product(
            members[i], members[j], range(len(sides) + len(witnesses)), R, R
        ):
            f.append([-e(k, a, d), -e(k, b, r)])
    for i, j, d in joint:
        for a, b, c in bad:
            if a == d:
                for k in range(len(sides)):
                    f.append([-e(j, k, b), -e(i, k, c)])
            if b == d:
                for k in range(len(sides) + len(witnesses)):
                    f.append([-e(k, i, a), -e(k, j, c)])
    return f, len(sides)


if __name__ == "__main__":
    with gzip.open(HERE / "two_trees.json.gz", "rt") as handle:
        data = json.load(handle)
    for case in CASES:
        use, ids, proof = data[case]
        f, n = problem(case, Selection(ids), use)
        if not replay([f.kept[i] for i in ids], proof):
            raise ValueError("Invalid proof")
        print(case, len(use), f.count, len(ids), len(proof))
