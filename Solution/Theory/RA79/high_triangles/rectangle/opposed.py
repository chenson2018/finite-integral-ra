"""Ordered entries at two return middles with opposite marks."""
from itertools import product


R = (1, -1)
A = R + (2, -2)
ENDS = [(0, 2), (1, -2), (3, -2)]
MIDDLES = (2, 4)
JOINT = [(0, 2, 2), (2, 1, 2), (0, 4, 2), (4, 3, 2)]
DEMANDS = {}


def legal(a, b, c):
    if abs(a) == abs(b) == abs(c):
        if abs(a) == 1:
            return a == b == -c
        return a != b or a == c
    return True


for d in A:
    DEMANDS[d] = [(a, b) for a, b in product(A, repeat=2) if legal(d, b, a)]


def word(row):
    return ''.join('+-<>'[A.index(d)] for d in row)


def link(x, y, d):
    return all(legal(d, b, a) for a, b in zip(x, y))


# Column order H,L,W,N,T.
ROWS = list(product(R + (2,), R + (-2,), A, R + (-2,), A))


def fits(x, matrix, joint=JOINT, middles=MIDDLES):
    if any(not legal(x[i], d, x[j]) for i, j, d in joint):
        return False
    for m in middles:
        for j, end in ENDS:
            if x[m] in R and x[j] == x[m] and matrix[j][m] != -end:
                return False
    return all(legal(x[i], d, x[j])
               for i, row in enumerate(matrix) for j, d in enumerate(row))


def tables():
    h = (2, 1, -1, -1, 2)
    l = (-1, -2, -2, 1, 2)
    n = (1, -1, 2, -2, -2)
    for w, t in product(ROWS, repeat=2):
        if w[2] in R or t[4] in R or w[4] not in R or t[2] not in R:
            continue
        matrix = (h, l, w, n, t)
        if not all(fits(x, matrix) for x in matrix):
            continue
        if all(link(matrix[i], matrix[j], d) for i, j, d in JOINT):
            yield matrix


def close(matrix, candidates=ROWS, joint=JOINT, middles=MIDDLES):
    rows = {x for x in candidates if fits(x, matrix, joint, middles)}
    edges = {d: {(x, y) for x, y in product(rows, repeat=2) if link(x, y, d)}
             for d in A}

    def size():
        return len(rows) + sum(len(pairs) for pairs in edges.values())

    def supported(x, y, d):
        for a, b in DEMANDS[d]:
            if not any((x, z) in edges[a] and (y, z) in edges[b] for z in rows):
                return False
        return True

    while True:
        old = size()
        rows = {x for x in rows
                if all((x, y) in edges[d] for y, d in zip(matrix, x))}
        if any(x not in rows for x in matrix):
            return None
        for d in A:
            edges[d] = {(x, y) for x, y in edges[d]
                        if x in rows and y in rows and supported(x, y, d)}
        if any((matrix[i], matrix[j]) not in edges[d] for i, j, d in joint):
            return None
        if old == size():
            return word(d for d in A if (matrix[0], matrix[1]) in edges[d])


if __name__ == '__main__':
    count = 0
    answers = []
    for table in tables():
        count += 1
        allowed = close(table)
        if allowed is not None:
            answers.append((word(table[2]), word(table[4]), allowed))
    print(count, len(answers))
    for result in sorted(answers):
        print(*result)
