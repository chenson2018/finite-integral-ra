"""Check the distinct-colour return case in Singleton.md for 79₈₃.

Run with Python 3. This finite calculation is separate from the Lean build.
"""
from itertools import product

# The cycle table in Separator.lean. Labels use the order 0, r, R, s, S.
TABLE = 0x16ffbd0fbbde47bdac93decf05041041
CONVERSE = (0, 2, 1, 4, 3)
LABELS = range(5)
DIVERSITY = range(1, 5)


def allowed(a, b, c):
    return (TABLE >> (25 * a + 5 * b + c)) & 1


# A witness for d = label(x,y) has labels a and converse(b) from x and y.
REQUIRED = [
    [(a, CONVERSE[b]) for a, b in product(DIVERSITY, repeat=2) if allowed(a, b, d)]
    for d in LABELS
]


def close(size, edges):
    """Keep only edges with possible endpoints and all required witnesses."""
    while True:
        masks = [[0] * 5 for _ in range(size)]
        for i, j, d in edges:
            masks[i][d] |= 1 << j
        kept = {
            (i, j, d) for i, j, d in edges
            if masks[i][0] and masks[j][0]
            and all(masks[i][a] & masks[j][b] for a, b in REQUIRED[d])
        }
        if len(kept) == len(edges):
            return edges
        edges = kept


def base():
    # Coordinates of a point are its three outgoing labels to high, low, middle.
    rows = [
        (h, l, w) for h, l, w in product((1, 2, 3), (1, 2, 4), DIVERSITY)
        if allowed(h, 2, l) and allowed(h, 3, w) and allowed(w, 3, l)
    ]
    edges = close(len(rows), {
        (i, j, d) for i, r in enumerate(rows) for j, s in enumerate(rows)
        for d in LABELS if (d or i == j)
        and all(allowed(d, b, a) for a, b in zip(r, s))
    })
    return {i: rows[i] for i in range(len(rows)) if (i, i, 0) in edges}, edges


def check(rows, edges, exceptional):
    # Type zero is the exceptional vertex e. Other types specify a row,
    # an ordinary colour, and the label to e. The colour of each return
    # vertex equals its coordinate index, so that coordinate must be blue.
    types = [(exceptional, 3, 0)] + [
        (i, c, x) for i, row in rows.items() for c in range(3)
        if row[c] > 2 for x in DIVERSITY if (i, exceptional, x) in edges
    ]
    graph = close(len(types), {
        (i, j, d) for i, (r, c, x) in enumerate(types)
        for j, (s, b, y) in enumerate(types) for d in LABELS
        if (d or i == j) and (r, s, d) in edges and allowed(d, y, x)
        and (d not in (1, 2) or c != b)
    })
    wall = {i for i, (r, _, _) in enumerate(types) if i and rows[r][2] < 3}
    candidates = {(i, j) for i, j, d in graph if i in wall and j in wall and d == 1}
    count = len(candidates)
    for p in sorted({v for pair in candidates for v in pair}):
        # Fix a vertex of type p and record its outgoing label to every point.
        refined = [(j, d) for i, j, d in graph if i == p]
        surviving = close(len(refined), {
            (a, b, d) for a, (i, x) in enumerate(refined)
            for b, (j, y) in enumerate(refined) for d in LABELS
            if (d or a == b) and (i, j, d) in graph and allowed(x, d, y)
        })
        for a, (j, x) in enumerate(refined):
            if (a, a, 0) not in surviving:
                if x == 1:
                    candidates.discard((p, j))
                if x == 2:
                    candidates.discard((j, p))
    if candidates:
        raise ValueError((rows[exceptional], candidates))
    print(f"Exceptional row {rows[exceptional]} eliminated all {count} candidate edges")


if __name__ == "__main__":
    rows, edges = base()
    if len(rows) != 12:
        raise ValueError(rows)
    for index in rows:
        check(rows, edges, index)
