"""Ordinary point types in the directed ten-cycle case."""

from itertools import product
from check import row
from aligned import A, R, legal


def solve():
    # High 0 through 4, then low 0 through 4.
    names = [2 * i for i in range(5)] + [2 * i + 1 for i in range(5)]
    matrix = [tuple(row(i, j, 1) for j in names) for i in names]
    sides = [2] * 5 + [-2] * 5
    labels = R + R
    high, low = range(5), range(5, 10)
    contacts = [(h, l) for h, l in product(high, low) if matrix[h][l] in R]

    def compatible(entries):
        return all(legal(a, matrix[i][j], b)
                   for i, a in entries for j, b in entries)

    def passes(q):
        if not compatible(list(zip(q, labels))):
            return False
        for h, l in contacts:
            if h in q[:2] or l in q[2:]:
                continue
            if not any(matrix[q[k]][h] in R and matrix[q[k + 2]][l] in R
                       for k in range(2)):
                return False
        return True

    targets = [q for q in product(high, high, low, low) if passes(q)]
    roots = [()]
    for i, b in enumerate(sides):
        roots = [v + (d,) for v in roots for d in (*R, b)
                 if compatible(list(enumerate(v + (d,))))]

    def possible(q, v):
        if not compatible(list(zip(q, labels)) + list(enumerate(v))):
            return False
        for h, l in contacts:
            if v[h] in R or v[l] in R:
                continue
            if not any(matrix[q[k]][h] in R and matrix[q[k + 2]][l] in R
                       for k in range(2)):
                return False
        return True

    options = {(q, v) for q in targets for v in roots if possible(q, v)}
    expected = {(((i + 2) % 5, (i + 1) % 5, 5 + i, 5 + (i - 1) % 5), matrix[i])
                for i in high}
    if options != expected or len(targets) != 5:
        raise ValueError(options)
    # The separators of H_i,L_i and H_i,L_(i-1) give the two blue gaps.
    def allowed(q, v, h, l):
        marks = {2} if v[l] in R else set()
        if v[h] in R:
            marks.add(-2)
        for k, d in enumerate(R):
            if matrix[q[k]][h] in R and matrix[q[k + 2]][l] in R:
                marks.add(d)
        return marks

    for q, v in options:
        i = matrix.index(v)
        for k in (0, 1):
            if allowed(q, v, i, 5 + (i - k) % 5) != {2}:
                raise ValueError("Missing lower mark")
            h = (i + 1 + k) % 5
            if allowed(q, v, h, 5 + (h - k) % 5) != {-2}:
                raise ValueError("Missing upper mark")
    print(len(roots), len(targets), len(options))


if __name__ == "__main__":
    solve()
