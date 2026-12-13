"""Signs of joint neighbours of a one-way hitter."""

from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "alignment"))
from aligned import A, R, bad, checked


def problem(sign):
    # +/- check the reverse entry [L,U]. Zero excludes a joint
    # edge between two negative neighbours of T.
    H = [0, 2]
    L = [1, 3]
    returns = [(2, 3, 4, sign), (0, 1, 5, 1)]
    more = [(0, -1), (1, -1), (2, 1), (3, 1), (3, -1)]
    if sign == -1:
        returns.append((2, 1, 6, -1))
        more = [(1, -1), (2, 1), (3, -1)]
    if sign == 0:
        L.append(4)
        returns = [(2, 3, 5, -1), (2, 4, 6, -1), (0, 1, 7, 1)]
        more = [(0, -1), (2, 1), (3, -1), (4, 1), (4, -1)]
    children = []
    for i, r in more:
        j = 4 + int(sign == 0) + len(returns) + len(children)
        children.append((i, j, r))
        if i in H:
            L.append(j)
            returns.append((i, j, j + 1, r))
        else:
            H.append(j)
            returns.append((j, i, j + 1, -r))
    V = range(4 + int(sign == 0) + len(returns) + len(children))
    y = len(V)
    rows = range(y + int(sign != 1))
    f = []

    def add(*a):
        f.append(list(a))

    def e(i, j, d):
        return 1 + 4 * (len(V) * i + j) + A.index(d)

    for i, j in product(rows, V):
        row = [e(i, j, a) for a in A]
        add(*row)
        for a, b in combinations(row, 2):
            add(-a, -b)
        if j in H:
            add(-e(i, j, -2))
        if j in L:
            add(-e(i, j, 2))
        if i == j:
            for d in R:
                add(-e(i, i, d))
    for i, j, k in product(rows, V, V):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))
    pairs = [(3, 4, 1)] if sign == 0 else []
    for h, l, w, d in returns:
        pairs.extend([(h, l, d), (h, w, 2), (w, l, 2)])
    for i, j, r in pairs:
        for k in rows:
            for a, b, c in bad:
                if k in V and a == r:
                    add(-e(j, k, b), -e(i, k, c))
                if b == r:
                    add(-e(k, i, a), -e(k, j, c))
    for h, l, w, d in returns:
        for i, d in product(rows, R):
            for k in H:
                add(-e(i, w, d), -e(i, k, d), e(k, w, -2))
            for k in L:
                add(-e(i, w, d), -e(i, k, d), e(k, w, 2))
        for i, j, r in children:
            add(-e(i, w, r), e(j, w, -2 if j in H else 2))
    for i, j, d in [(0, 1, 1), (1, 0, 1), (0, 2, -1), (2, 1, -1), (1, 2, 2)]:
        add(e(i, j, d))
    if sign == 1:
        for i, j, d in product(H, L, R):
            add(-e(i, j, d), -e(j, i, -d))
        add(-e(3, 1, 1), e(1, 3, -2))
    else:
        if sign == -1:
            witnesses = [(5, 1, -1)]
            add(-e(1, 3, -2))
        else:
            witnesses = [(6, 4, 1)]
            for i, j, d in [
                (0, 7, 2),
                (1, 7, -2),
                (2, 7, 1),
                (1, 3, -2),
                (1, 4, -2),
                (3, 1, -2),
                (4, 1, -2),
            ]:
                add(e(i, j, d))
        for i, (w, l, d) in enumerate(witnesses, y):
            for k in V:
                for a, b, c in bad:
                    if a == d:
                        add(-e(i, k, b), -e(l, k, c))
                        add(-e(i, k, b), -e(w, k, c))
    return f


hints = {
    0: [
        [-336, -164],
        [-350, 279, 280],
        [-737, 736],
        [200, 199, 55, 967],
        [-193, 51],
        [335, 264, 407, 406, -377, 336, 333],
        [-193, 407, 336, 311, 369, 226, 867, 380, 413, 415, 55, -165],
        [-160, -320],
        [-165, -193, 407, 415, -320],
        [-310, 240],
        [56, 407, -320],
        [-874, 51],
        [-227, 242, 343, 241, 234, -199],
        [-266, 555, -246],
        [-918, 847, 848, -910],
        [-335, 848, 968, 919, 912, 257, -272, -554, 261, 550, 551, -320],
        [242, 968, -320, 559, 200, 874],
        [-56, -320],
        [-365, 404],
        [-165, 392, 365],
        [-320],
        [-446],
        [-162],
        [-213, 70],
        [-480, -244],
        [-209, 67],
        [72],
        [-299],
    ],
    1: [
        [-929, -514, -936, 907],
        [-897, 907],
        [-191, 201, 142, -256],
        [-149, 215],
        [-778, 771],
        [-77, 144],
        [-117, -213, 215, 896, -125],
        [-120, 177, 181, 182, 113],
        [907, -936, -514, -521],
        [-645, 656, -197],
        [-656, 142, 191, 190, 146],
        [-653, -218],
        [-237, 663, 686, -197, -654],
        [-197, 190],
        [-654, 679, 663, 231, 215],
        [-648, 656, 215, 231],
        [-920, 933, -151],
        [-229, 215],
        [111, 237, 863, -94, -230, 119, 781, 525, 113, -777, -521, -645, -653],
        [237, -329, -213, -80, -94, -230, 781, 525, -777, -521, -645, -653],
        [-653, -645, 525, -94, 728, -213, -230, -151, 78],
        [-144, 189, 190, 145],
        [-177, 144],
        [-656, 127],
        [127],
        [656],
        [-217],
        [-326],
    ],
    -1: [
        [-122, 176],
        [-165, -65],
        [-178, -65],
        [-294, 192, -177],
        [176, 243, -190, -133, 123],
        [-502, 484, -190],
        [-481, 502, -65],
        [-684, 712, 709, 697, 698],
        [268, 684, 265],
        [-122, 279, -269],
        [-65],
    ],
}

if __name__ == "__main__":
    for d in (1, -1, 0):
        f = problem(d)
        if not checked(f, hints[d]):
            raise ValueError("invalid proof")
        print(d, len(f), len(hints[d]))
