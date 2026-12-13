"""Ordered high hits under the hypotheses of README.md. Standard Python 3."""
from itertools import permutations, product


def clauses(case, k=None, orientation=None):
    formula = []
    keys = {}
    heads = []

    def atom(*key):
        return keys.setdefault(key, len(keys) + 1)

    def hit(i, j):
        return atom("hit", i, j)

    def arrow(i, j, sign):
        return atom("arrow", i, j, sign)

    def tail(i, j, sign):
        return atom("tail", i, j, sign)

    def add(*literals):
        formula.append(list(literals))

    def pair(i):
        # A jointly red pair hit in opposite signs by the active i.
        u, v = len(vertices), len(vertices) + 1
        vertices.extend([u, v])
        heads.append((u, v))
        add(arrow(i, u, 1))
        add(arrow(i, v, 2))

    if case == "fork":
        vertices = list(range(5))
        hitters = [0, 1, 2]
        for i, j in product(hitters, [1, 2]):
            add(hit(i, 2 + j) if i == j else -hit(i, 2 + j))
        add(hit(0, 1))
        add(hit(1, 0))
        add(hit(0, 2))
        add(hit(3, 4))
        for i in [3, 0, 2]:
            pair(i)
    elif case == "cycle":
        vertices = list(range(7))
        hitters = [3, 4, 5]
        for i in range(3):
            add(hit(i, (i + 1) % 3))
            add(hit(i + 3, i))
            add(-hit(i, 6))
        add(hit(3, 6))
        add(arrow(1, 2, 1))
        vertices.append(7)
        add(arrow(2, 7, 1))
        pair(0)
    elif case == "row":
        vertices = list(range(5))
        hitters = [0, 1, 2]
        for i in range(3):
            add(hit(i, (i + 1) % 3))
        add(hit(2, 3))
        add(hit(k - 1, 4))
        add(orientation * hit(3, k))
        add(-orientation * hit(3, 4))
        pair(1)
        pair(3)
    else:
        raise ValueError(case)

    signs = (1, 2)
    for i in vertices:
        add(-hit(i, i))
        add(*(hit(j, i) for j in hitters))
    for u, v in heads:
        for j in vertices:
            add(-hit(u, j), -hit(v, j))
    for i, j in product(vertices, repeat=2):
        add(-hit(i, j), arrow(i, j, 1), arrow(i, j, 2))
        for d in signs:
            add(-arrow(i, j, d), hit(i, j))
        add(-arrow(i, j, 1), -arrow(i, j, 2))
        for t in vertices:
            add(-hit(i, j), -hit(j, t), -hit(i, t))
            if case == "fork":
                add(-hit(i, j), -hit(j, t), -hit(t, i))
            add(-hit(j, t), hit(j, i), hit(i, t),
                tail(i, t, 1), tail(i, t, 2))
            for d in signs:
                add(-tail(i, t, d), -arrow(i, j, d), hit(j, t))

    if case == "cycle":
        for i, j, t in permutations(vertices, 3):
            wall = atom("wall", i, j, t)
            for a in vertices:
                add(wall, hit(i, t), hit(j, t), hit(a, i), hit(a, j), -hit(a, t))
            for d in signs:
                add(-wall, -arrow(i, j, d), tail(i, t, 3 - d))
                add(-wall, -arrow(i, j, d), tail(j, t, d))
    return formula


def refute(formula):
    """Return the number of conflicting leaves, failing on any solution."""
    while True:
        if [] in formula:
            return 1
        if not formula:
            raise RuntimeError("a satisfying assignment survived")
        units = {c[0] for c in formula if len(c) == 1}
        if not units:
            break
        if any(-x in units for x in units):
            return 1
        formula = [[x for x in c if -x not in units]
                   for c in formula if units.isdisjoint(c)]
    x = min(formula, key=len)[0]
    return refute(formula + [[x]]) + refute(formula + [[-x]])


if __name__ == "__main__":
    cases = [("fork",), ("cycle",)]
    cases.extend(("row", k, d) for k, d in product((1, 2), (1, -1)))
    for args in cases:
        formula = clauses(*args)
        print(*args, len(formula), refute(formula))
