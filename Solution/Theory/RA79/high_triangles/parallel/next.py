"""Separated negative companions of an unseparated reciprocal pair."""
from itertools import product
from pathlib import Path

from turns import A, R, bad, sampling

HERE = Path(__file__).resolve().parent


def problem(side):
    # H,L,W,N,V,J,T,P,S. A separate probe G is used in the end tests.
    ends = [2, -2, 0, -2, 0, 2, 0, 2, 0]
    returns = [(0, 1, 2, 1), (0, 3, 4, -1), (5, 3, 6, 1), (7, 1, 8, -1)]
    children = [(0, 3, -1), (3, 5, -1), (1, 7, 1)]
    ends.append(side)
    choices = [(3, 1), (5, 1), (5, -1), (7, 1), (7, -1)]
    choices.extend([(9, 1), (9, -1)])
    for i, d in choices:
        j = len(ends)
        ends.extend([-ends[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if ends[i] == 2 else (j, i, j + 1, -d))
    witnesses = []
    for h, l, w, _ in returns[:4]:
        for a, b in product(R, R):
            witnesses.extend([(h, w, a, b), (w, l, a, b)])

    # In the matrix test, retain the actual positive high target u at
    # a low sample y from L. Take y with w < y on the W,L side.
    u = len(ends)
    ends.append(2)
    f, e = sampling(ends, returns, children, witnesses, overlap=True, extra=6)
    facts = [(0, 1, 1), (1, 0, -1), (0, 2, -1), (1, 2, -2),
             (0, 3, -1), (1, 3, 1), (3, 1, -1), (5, 6, 2), (3, 6, -2),
             (5, 1, -2), (1, 5, 2)]
    for i, j, d in facts:
        f.append([e(i, j, d)])
    for i in range(len(ends)):
        for l in (1, 3):
            f.append([-e(0, i, 2), -e(l, i, -2)])

    f.append([-e(7, 1, -1), -e(1, 7, -1)])
    f.append([-e(3, 0, 1), -e(3, 5, 1), -e(5, 3, 1)])
    y = len(ends) + len(witnesses)
    w = y + 1
    f.append([e(y, u, 1)])
    for i, j in ((y, 1), (w, 2), (u, 7)):
        for k, d in product(range(u), A):
            f.append([-e(j, k, d), e(i, k, d)])
    for a, b, c in bad:
        if a == 2:
            for k in range(len(ends)):
                f.append([-e(y, k, b), -e(w, k, c)])
    for z, (r, s) in enumerate(product(R, R), w + 1):
        for i, d in ((y, r), (w, s)):
            for a, b, c in bad:
                if a == d:
                    for k in range(len(ends)):
                        f.append([-e(z, k, b), -e(i, k, c)])
    columns = list(product(range(7), repeat=2)) + [(9, j) for j in range(7)]
    return f, [[e(i, j, d) for d in A] for i, j in columns]
