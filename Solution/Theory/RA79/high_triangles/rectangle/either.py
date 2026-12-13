"""A silent high and a silent low cannot coexist."""

from itertools import combinations, product
import json
from pathlib import Path

from dual import A, R, bad
from aligned import checked

MARKS = (">-+<", "+><-", "-+-+")


def problem(marks):
    ends = [2, -2, 0, -2, 0, -2, 2, 0, 2, 0, -2, -2]
    returns = [(0, 1, 2), (0, 3, 4), (6, 5, 7), (8, 5, 9)]
    children = [(0, 1, 1), (0, 3, -1), (5, 6, 1), (5, 8, -1)]
    columns = range(12)
    x, y, z = 12, 13, 14
    rows = range(18)
    f = []

    def add(*c):
        f.append(list(c))

    def e(i, j, d):
        return 1 + 4 * (12 * i + j) + A.index(d)

    for i, j in product(rows, columns):
        labels = [e(i, j, d) for d in A]
        add(*labels)
        for a, b in combinations(labels, 2):
            add(-a, -b)
        if ends[j]:
            add(-e(i, j, -ends[j]))
        if i == j:
            add(e(i, j, 2), e(i, j, -2))
    for i, j, k in product(rows, columns, columns):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))

    def last(i, j, d):
        for a, b, c in bad:
            if a == d:
                for k in columns:
                    add(-e(j, k, b), -e(i, k, c))

    def joint(i, j, d):
        last(i, j, d)
        for a, b, c in bad:
            if b == d:
                for k in rows:
                    add(-e(k, i, a), -e(k, j, c))

    for j, b in enumerate(ends):
        if b:
            add(e(5 if b == 2 else 0, j, b))
    for i, j, d in children:
        joint(i, j, d)
        add(e(j, 0, -d))
        add(e(j, 5, -d))
        add(e(j, j + 1, -ends[i]))
    for h, l, w in returns:
        joint(h, w, 2)
        joint(w, l, 2)
        for i, j, d in product(rows, columns, R):
            if ends[j]:
                add(-e(i, w, d), -e(i, j, d), e(j, w, -ends[j]))
        for i, j, d in children:
            add(-e(i, w, d), e(j, w, -ends[j]))
    for (i, j), c in zip([(0, 7), (0, 9), (5, 2), (5, 4)], marks):
        add(e(i, j, A["+-<>".index(c)]))

    # Ordinary samples from H and N+ with a common red predecessor.
    for i, j in [(x, 0), (y, 1)]:
        for k, d in product(range(10), A):
            add(-e(j, k, d), e(i, k, d))
    last(x, y, -2)
    last(x, z, -1)
    last(y, z, -1)

    # Low targets chosen after the ordinary samples.
    for j, d in [(10, 1), (11, -1)]:
        add(e(x, j, d))
        add(e(j, 0, -d))
        add(e(j, 5, -d))

    # Witnesses at coupled blue sides L,T+ and L,T-.
    for i, w, a, b in [(15, 7, -1, 1), (16, 9, 1, 1), (17, 9, 1, -1)]:
        last(5, i, a)
        last(w, i, b)

    return f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    proofs = json.loads(Path(__file__).with_name("either.json").read_text())
    for marks in MARKS:
        f = problem(marks)
        indices, hints = proofs[marks]
        if not checked([f[i] for i in indices], hints):
            raise ValueError("Invalid conflict proof")
        print(marks, len(f), len(indices), len(hints))
