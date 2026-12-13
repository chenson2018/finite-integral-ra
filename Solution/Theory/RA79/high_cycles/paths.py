"""Classify directed paths with no extra reciprocal edges.

Use 1 for forward red, 2 for reverse red and 3 for forward blue.
Run with python3 -B paths.py from this directory.
"""

from itertools import product
from check import check, triangle

PAIRS = [(3, 3), (1, 3), (2, 3), (3, 1), (3, 2)]


def admissible(table):
    vertices = range(len(table))
    for i, j, k in product(vertices, repeat=3):
        if not triangle(table[i][j], table[j][k], table[i][k]):
            return False

    for i, j in product(vertices, repeat=2):
        if table[i][j] != 3:
            continue
        # A row that hits j but misses i witnesses a support difference.
        if not any(row[i] == 3 and row[j] != 3 for row in table):
            continue
        missed = {table[i][k] for k in vertices if table[k][j] == 3}
        if 1 in missed and 2 in missed:
            return False
    return True


def extend(table, cycle=False):
    n = len(table)
    incoming = [3] * n
    outgoing = [3] * n

    def grow(i):
        if i == n - 1:
            choices = [(1, 2)]
        elif cycle and i == 0:
            choices = [(2, 1)]
        else:
            choices = PAIRS
        for incoming[i], outgoing[i] in choices:
            # Test the completed suffix including the new vertex.
            block = [table[j][i:] + [incoming[j]] for j in range(i, n)]
            block.append(outgoing[i:] + [3])
            if admissible(block):
                if i == 0:
                    yield block
                else:
                    yield from grow(i - 1)

    yield from grow(n - 1)


def reverse(table):
    return [[3 - a if a != 3 else 3 for a in reversed(row)] for row in reversed(table)]


def model(indices):
    return [[1 if (j - i) % 3 == 1 else 2 if j == i - 1 else 3 for j in indices]
            for i in indices]


def compare(actual, expected):
    if sorted(actual) != sorted(expected):
        raise RuntimeError("unexpected list of tables")


def verify():
    paths = [[[3]]]
    for n in range(2, 9):
        if n in (7, 8):
            cycles = [u for t in paths for u in extend(t, cycle=True)]
            print("Cycle", n, "tables", len(cycles))
            if n == 7:
                seven = [[(3, 1, 3, 1, 3, 3, 2)[(j - i) % n] for j in range(n)]
                         for i in range(n)]
                compare(cycles, [seven, reverse(seven)])
                # The complementary table is equivalent by reversing
                # the order of the vertices and both red signs.
                check([[(a,) for a in row] for row in seven], [(0, 1), (2, 2), (5, 1)])
            else:
                compare(cycles, [])

        paths = [u for t in paths for u in extend(t)]
        print("Path", n, "tables", len(paths))

    eight = model(range(8))
    compare(paths, [eight, reverse(eight)])

    for distance in range(8, 13):
        indices = sorted(set(range(5)) | set(range(distance - 4, distance + 1)))
        base = model(indices)
        survivors = []
        for a, b in PAIRS:
            trial = [row.copy() for row in base]
            trial[0][-1], trial[-1][0] = a, b
            if admissible(trial):
                survivors.append(trial)
        compare(survivors, [base])
        print("Endpoint distance", distance, "tables", len(survivors))


if __name__ == "__main__":
    verify()
