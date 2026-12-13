"""At most six components if no reciprocal pair is in a joint triangle."""
import gzip
import json
from itertools import combinations, product, permutations

import sys

from incident import HERE, R, base

sys.path.insert(0, str(HERE.parent / "matching"))
from octahedron import replay


def problem(n, a, b, c, extra, clauses=None):
    ends = {i: 2*(-1)**i for i in range(2*n)}
    returns = [(2*i, 2*i+1, 2*n+i, 0) for i in range(n)]
    children = []
    size = 3*n
    for i, r in product(range(extra), R):
        j = size
        size += 2
        ends[j] = -ends[i]
        children.append((i, j, r))
        returns.append((i, j, j+1, r) if ends[i] == 2 else (j, i, j+1, -r))

    f, e, add, misses = base(size, ends, returns, children, clauses)
    for h, l, w, _ in returns[:n]:
        add(-e(h, l, -2))
        add(-e(l, h, 2))
        add(e(h, w, 2))
        add(e(l, w, -2))
        for i in ends:
            if i in (h, l):
                continue
            if i < 2*n:
                if ends[i] == 2:
                    add(e(i, l, -2))
                else:
                    add(e(i, h, 2))
            else:
                for x, y in product(misses(i, h), misses(i, l)):
                    add(*x, *y)
    for side in (0, 1):
        probes = range(side, 2*n, 2)
        blue = ends[side]
        for triple in combinations(probes, 3):
            add(*[-e(i, j, blue) for i, j in permutations(triple, 2)])
        for i in probes:
            other = [j for j in probes if i != j]
            for subset in combinations(other, n-a):
                add(*[-e(j, i, blue) for j in subset])
            for subset in combinations(other, 5):
                add(*[e(j, i, blue) for j in subset])
                add(*[e(i, j, blue) for j in subset])
    for j in range(1, n):
        add(e(2*j, 0 if j <= a else 2*n, 1 if j <= b or a < j <= a+c else -1))
    return f


cases = [
    (7, 2, 0, 2, 6),
    (7, 2, 1, 2, 0),
    (7, 3, 2, 1, 6),
    (7, 3, 2, 2, 8),
    (7, 4, 2, 1, 0),
    (7, 4, 2, 2, 0),
]

class Selected(list):
    def __init__(self, indices):
        self.selected = set(indices)
        self.total = 0

    def append(self, clause):
        if self.total in self.selected:
            super().append(clause)
        self.total += 1


if __name__ == "__main__":
    with gzip.open(HERE / "limited.json.gz", "rt") as stream:
        proofs = json.load(stream)
    for case, (indices, hints) in zip(cases, proofs, strict=True):
        f = problem(*case, clauses=Selected(indices))
        if not replay(f, hints):
            raise ValueError("invalid proof")
        print(*case, f.total, len(f), len(hints))
