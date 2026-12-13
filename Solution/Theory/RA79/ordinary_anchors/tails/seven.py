"""A seven-support end cannot satisfy the signed-tail cover property."""


from itertools import combinations, product

V = range(7)
ALL = [(i,) for i in V] + list(combinations(V, 2))
FIXED = [(1, 2), (3, 4), (5, 6)]


def parents():
    # 0 is minimal. If i occurs in a fixed target, a proper superset
    # of support i must be the other member of that target.
    for p in product(
        (-1, 1, 2, 3, 4, 5, 6),
        (-1, 2), (-1, 1),
        (-1, 4), (-1, 3),
        (-1, 6), (-1, 5),
    ):
        if all(j < 0 or p[j] < 0 for j in p):
            yield p


def test(p):
    possible = [
        [t for t in ALL if k not in t and all(p[i] < 0 or p[i] in t for i in t)]
        for k in V
    ]
    rows = [[t] for t in FIXED] + possible[3:]
    while True:
        changed = False
        for k in V:
            keep = []
            for t in rows[k]:
                missing = set(V) - {k} - set(t) - {i for i in V if p[i] == k}
                if len(t) == 1:
                    ok = len(missing) <= 4
                else:
                    a, b = t
                    ok = any(not missing.difference(x, y)
                             for x in rows[a] for y in rows[b])
                if ok:
                    keep.append(t)
            if not keep:
                return False
            if len(keep) < len(rows[k]):
                changed = True
                rows[k] = keep
        if not changed:
            return True

if __name__ == '__main__':
    result = [test(p) for p in parents()]
    print(len(result), sum(result))
    assert len(result) == 135 and not any(result)
