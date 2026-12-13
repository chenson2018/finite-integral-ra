"""Exclude three reciprocal pairs with every ordered comparison between pairs blue."""
import json
from itertools import product

from incident import HERE, base, checked


def problem(d):
    ends = {i: 2*(-1)**i for i in range(6)} | {8: 2, 10: 2}
    returns = [(0, 1, 6, 1), (2, 3, 7, 1), (8, 1, 9, -1), (10, 3, 11, -1)]
    companions = [(1, 8, 1), (3, 10, 1)]
    f, e, add, misses = base(12, ends, returns, companions)
    for a, r in enumerate((1, 1, d)):
        h, l = 2*a, 2*a+1
        add(e(h, l, r))
        add(e(l, h, -r))
        for i in ends:
            if i in (h, l):
                continue
            if i < 6:
                add(e(i, h, 2))
                add(e(i, l, -2))
            else:
                for x, y in product(misses(i, h), misses(i, l)):
                    add(*x, *y)
    return f


if __name__ == "__main__":
    proofs = json.loads((HERE / "components.json").read_text())
    for d, (indices, hints) in zip((1, -1), proofs, strict=True):
        f = problem(d)
        if not checked([f[i] for i in indices], hints):
            raise ValueError("invalid proof")
        print(d, len(f), len(indices), len(hints))
