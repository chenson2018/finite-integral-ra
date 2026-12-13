"""A blue pair between opposite ends with a required red middle."""
from itertools import combinations, product
from aligned import A, R, bad, checked

# Each string below is just a choice of enough auxiliary probes for
# the calculation. No restriction on the represented graph is imposed.
# A root is a signed target of a, z or b. Each root listed in the
# second tuple receives a companion at the indicated red sign.
templates = {
    'A': ((4, 5), ()),
    'B': ((4,), ((4, -1),)),
    'C': ((6, 7, 11), ((11, -1),)),
    'D': ((7,), ((7, -1),)),
    'E': ((6, 7), ()),
    'F': ((3, 5, 7), ((5, 1), (7, 1), (7, -1))),
    'G': ((6, 10), ((10, 1), (10, -1))),
    'H': ((1, 5), ((1, -1), (5, -1))),
    'I': ((5, 6), ((5, -1), (6, 1))),
    'J': ((6, 7, 11), ((11, 1),)),
    'K': ((1, 3, 4, 5, 6, 7, 8, 11), ((1, 1), (3, 1), (7, 1))),
}
pairs = [(i, (i+e) % 3) for i in range(3) for e in range(2)]
table = ('AAAAAA', 'BBBBBB', 'CDEFFG', 'HDEIHH', 'JDEIKG', 'JDEIII')


def problem(signature, template):
    roots, extra = templates[template]
    # The four entries for each ordinary point denote the colours of
    # its high +, high -, low +, low - targets, in that order.
    colours = [(1, 2, 1, 2), signature, (2, 0, 2, 0)]
    # For endpoint indices keep (side, colour), with high = +1, low = -1.
    endpoints = {}
    for i, k in enumerate(roots):
        endpoints[i] = (1 if k % 4 < 2 else -1, colours[k // 4][k % 4])
    size = len(roots)
    children = []
    returns = []
    for k, d in extra:
        i = roots.index(k)
        side, c = endpoints[i]
        j = size
        size += 2
        endpoints[j] = (-side, (c + d) % 3)
        children.append((i, j, d, -side))
        if side == 1:
            returns.append((i, j, j + 1, d))
        else:
            returns.append((j, i, j + 1, -d))

    # Fixed high H of colour 0 and its positive low companion L of colour 1.
    H, L, W = size, size + 1, size + 2
    endpoints[H], endpoints[L] = (1, 0), (-1, 1)
    returns.append((H, L, W, 1))
    children.append((H, L, 1, -1))
    size += 3
    probes = range(size)
    a, z, b = size, size + 1, size + 2
    points = range(size + 3)
    formula = []

    def add(*clause):
        formula.append(list(clause))

    def e(i, j, d):
        return 1 + 4 * (i * size + j) + A.index(d)

    for i, j in product(points, probes):
        row = [e(i, j, d) for d in A]
        add(*row)
        for u, v in combinations(row, 2):
            add(-u, -v)
        if i == j:
            for d in R:
                add(-e(i, j, d))
        if j not in endpoints:
            continue
        side, c = endpoints[j]
        add(-e(i, j, -2 * side))
        if i in endpoints:
            side_i, c_i = endpoints[i]
            diff = (c - c_i + 1) % 3 - 1
            label = diff if diff and side_i == side else 2 * side
            add(e(i, j, label))
        if i >= size:
            for d in R:
                pos = 2 * (side == -1) + (d == -1)
                if colours[i - size][pos] != c:
                    add(-e(i, j, d))

    for i, k in enumerate(roots):
        add(e(size + k // 4, i, 1 if k % 2 == 0 else -1))
    for i, h, l in ((a, 2, 1), (z, 2, -2), (b, -1, -2)):
        add(e(i, H, h))
        add(e(i, L, l))

    for k in probes:
        for i, j, d in ((a, z, 1), (z, b, 1), (a, b, 2)):
            for r, s, t in bad:
                if r == d:
                    add(-e(i, k, t), -e(j, k, s))
    for i, j, k in product(points, probes, probes):
        if i in endpoints and j in endpoints and k in endpoints:
            continue
        for r, s, t in bad:
            add(-e(i, j, r), -e(j, k, s), -e(i, k, t))

    for h, l, w, d in returns:
        for i, j, label in ((h, l, d), (h, w, 2), (w, l, 2)):
            for k in points:
                for r, s, t in bad:
                    if k < size and r == label:
                        add(-e(j, k, s), -e(i, k, t))
                    if s == label:
                        add(-e(k, i, r), -e(k, j, t))
        for i in points:
            for r in R:
                for k, (side, _) in endpoints.items():
                    add(-e(i, w, r), -e(i, k, r), e(k, w, -2 * side))
        for i, j, r, side in children:
            add(-e(i, w, r), e(j, w, -2 * side))
    return formula


if __name__ == '__main__':
    total = count = 0
    for i, high in enumerate(pairs):
        for j, low in enumerate(pairs):
            clauses = problem(high + low, table[i][j])
            if not checked(clauses, []):
                raise RuntimeError((high, low))
            count += 1
            total += len(clauses)
    print(count, total)
