"""Directed cycles and paths of mixed red crossings."""
import gzip
import json
import sys
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parent.parent / "alignment"))
from turns import R, sampling
from threebad import replay


def graph(kind):
    size = {"cycle8": 8, "cycle12": 12, "path12": 12, "square": 5, "ten": 10}[kind]
    side = [2 if i % 2 == 0 else -2 for i in range(size)]
    if kind == "square":
        side[4] = -2
    if kind == "ten":
        side.extend([2, -2])
    facts, returns, witnesses = [], [], []

    def connect(i, j):
        h, l = (i, j) if side[i] == 2 else (j, i)
        m = len(side)
        side.append(0)
        returns.append((h, l, m, 1 if h == i else -1))
        facts.extend([(h, m, 2), (l, m, -2), (i, j, 1), (j, i, -1)])
        if kind in ("cycle8", "ten"):
            for x, a, b in product((h, l), R, R):
                witnesses.append((x, m, a, b))

    cutoff = 4 if kind == "square" else size
    for i in range(cutoff):
        if kind == "path12" and i == size - 1:
            continue
        connect(i, (i + 1) % cutoff)
    for i, j in product(range(0, cutoff, 2), range(1, cutoff, 2)):
        if abs(i - j) == 1 or (kind != "path12" and abs(i - j) == cutoff - 1):
            continue
        facts.extend([(i, j, -2), (j, i, 2)])
    if kind == "square":
        facts.extend([(2, 4, -2), (4, 2, 2)])
        m = len(side)
        side.append(0)
        facts.extend([(0, m, 2), (4, m, -2)])
        # Zero skips the joint red comparison. Both blue sides are used.
        returns.append((0, 4, m, 0))
    f, e = sampling(side, returns, [], witnesses, overlap=size == 12)
    for i, j, d in facts:
        f.append([e(i, j, d)])
    if kind == "ten":
        for i, j in product(range(12), repeat=2):
            if side[i] == 2 and side[j] == -2:
                f.extend([[-e(i, j, -2), e(j, i, 2)], [-e(j, i, 2), e(i, j, -2)]])
        for r in (1, -1):
            for x, y in product(range(0, 10, 2), range(1, 10, 2)):
                roots = list(range(10)) + [x, y]
                f.append([-e(i, j, row(k, j, r))
                          for i, k in enumerate(roots) for j in range(10)])
    return f


def row(i, j, r):
    blue = 2 if j % 2 == 0 else -2
    if i % 2 != j % 2:
        a = (j - i) % 10
        return 1 if a == 1 else -1 if a == 9 else blue
    u = r if i % 2 == 0 else -r
    k = (u * (j - i)) % 10
    return -u if k == 2 else u if k == 4 else blue


if __name__ == "__main__":
    for kind in ("square", "cycle8", "cycle12", "path12", "ten"):
        with gzip.open(HERE / f"cert{kind}.json.gz", "rt") as file:
            ids, hints = json.load(file)
        clauses = graph(kind)
        if not replay([clauses[i] for i in ids], hints):
            raise ValueError(kind)
        print(kind, len(clauses), len(ids), len(hints))
