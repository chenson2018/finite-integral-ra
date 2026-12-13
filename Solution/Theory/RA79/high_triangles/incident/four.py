"""An independent triple of representatives excludes a fourth component."""
import json
from itertools import product

from incident import HERE, R, base, checked

options = {1: [5, 9, 13], -1: [4, 9, 10, 13, 14]}


def problem(d):
    ends = {i: 2*(-1)**i for i in range(8)}
    returns = [(0, 1, 8, 0), (2, 3, 9, d), (4, 5, 10, 1), (6, 7, 11, 1)]
    companions = []
    n = 12
    for k in options[d]:
        i, j, r = k // 2, n, R[k % 2]
        n += 2
        ends[j] = -ends[i]
        companions.append((i, j, r))
        returns.append((i, j, j+1, r) if ends[i] == 2 else (j, i, j+1, -r))
    f, e, add, misses = base(n, ends, returns, companions)
    for h, l, _, r in returns[:4]:
        if r:
            add(e(h, l, r))
        else:
            add(-e(h, l, -2))
        add(-e(l, h, 2))
        for i in ends:
            if i in (h, l):
                continue
            if i < 8:
                if i % 2 == 1 or (i and h):
                    add(e(i, h, 2))
                if i % 2 == 0:
                    add(e(i, l, -2))
            else:
                for x, y in product(misses(i, h), misses(i, l)):
                    add(*x, *y)
    return f

if __name__ == "__main__":
    proofs = json.loads((HERE / "four.json").read_text())
    for d, (indices, hints) in zip(options, proofs, strict=True):
        f = problem(d)
        if not checked([f[i] for i in indices], hints):
            raise ValueError("invalid proof")
        print(d, len(f), len(indices), len(hints))
