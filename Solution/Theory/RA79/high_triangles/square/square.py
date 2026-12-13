"""A joint red K4 cannot have two high vertices and two low vertices."""
from itertools import combinations, product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alignment"))
from aligned import A, R, bad, checked, legal


def formula():
    # Each end probe is assigned the only possible blue comparison towards it.
    ends = {0: 2, 1: 2, 2: -2, 3: -2}
    middles = []
    children = []
    demands = []
    # A return for each corner of the square. Variables 1 to 4 give its sign.
    for w, (h, l) in enumerate(product((0, 1), (2, 3)), 4):
        middles.append((h, l, w))
        for j, r in product((h, l), R):
            demands.append((w, j, r))
    # Both signed conditional companions for each of the four roots.
    for k, (i, r) in enumerate(product(range(4), R)):
        j = 8 + 2*k
        ends[j] = -ends[i]
        children.append((i, j, r))
        h, l = (i, j) if i < 2 else (j, i)
        middles.append((h, l, j+1))
    probes = range(24)
    rows = range(len(probes) + len(demands))
    f = []

    def add(*args):
        f.append(list(args))

    def e(i, j, d):
        return 5 + 4*(i*len(probes) + j) + A.index(d)

    for i, j in product(rows, probes):
        labels = [e(i, j, d) for d in A]
        add(*labels)
        for x, y in combinations(labels, 2):
            add(-x, -y)
        if j in ends:
            add(-e(i, j, -ends[j]))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
    for i, j, k in product(rows, probes, probes):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))

    def joint(i, j, d, *guard):
        for a, b, c in bad:
            if b == d:
                for k in rows:
                    add(*guard, -e(k, i, a), -e(k, j, c))
            if a == d:
                for k in probes:
                    add(*guard, -e(j, k, b), -e(i, k, c))

    # Name the two probes at each end in the direction of a joint red arrow.
    joint(0, 1, 1)
    joint(2, 3, 1)
    for h, l, w in middles[:4]:
        for r in R:
            joint(h, l, r, -r*(w-3))
    for i, j, r in children:
        joint(i, j, r)
    for h, l, w in middles:
        joint(h, w, 2)
        joint(w, l, 2)
        for i, j, r in product(rows, ends, R):
            add(-e(i, w, r), -e(i, j, r), e(j, w, -ends[j]))
        for i, j, r in children:
            add(-e(i, w, r), e(j, w, -ends[j]))

    # A common red neighbour of ordinary samples from a joint blue pair.
    for z, (w, j, r) in enumerate(demands, len(probes)):
        for k, b, c in product(probes, A, A):
            if not legal(r, b, c):
                add(-e(z, k, b), -e(w, k, c))
                add(-e(z, k, b), -e(j, k, c))
    return f


if __name__ == "__main__":
    f = formula()
    indices, hints = json.loads((HERE / "square.json").read_text())
    if not checked([f[i] for i in indices], hints):
        raise ValueError("invalid certificate")
    print(len(f), len(indices), len(hints))
