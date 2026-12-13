"""Pair two copies of the unique residual six-column matrix.

Run python3 -B one.py | python3 -B both.py, with assertions enabled.
"""

import sys
from collections import defaultdict
from itertools import combinations, product

from one import G, N

ALL = range(2 * N)


def read_extensions(lines):
    # Use 3 for blue in either direction until the last two tests.
    rows = {}
    ordinary = set()
    end = []
    for line in lines:
        head, *rest = line.replace("4", "3").split()
        if head == "low":
            assert rest[N + 1] == "rows"
            incoming = "".join(x[-1] for x in rest[:N])
            outgoing = rest[N][:N]
            assert tuple(x[:N] for x in rest[:N]) == G
            assert (incoming, outgoing) not in rows
            rows[incoming, outgoing] = set(rest[N + 2 :])
        elif head == "end":
            end.append(line.split())
        else:
            ordinary.add(head)
    assert end == [["end", "0", "4095", *G]]
    assert len(rows) == 141 and len(ordinary) == 33
    return rows, ordinary


def pairs(extensions):
    """First assign the six low probes on the high columns, then the reverse.

    Each variable chooses a line from the one-sided output. Pairs on
    the same side must see one another's rows. Opposite entries must
    describe the same ordered labels in their two projections.
    """
    lines = list(extensions)

    def compatible(i, j, a, b):
        if i // N != j // N:
            return a[0][j % N] == b[1][i % N] and a[1][j % N] == b[0][i % N]
        return (
            a[1] + G[i % N][j % N] in extensions[b]
            and b[1] + G[j % N][i % N] in extensions[a]
        )

    # A bit per line. For each choice at i, precompute compatible choices at j.
    allowed = {}
    for i, j in product(ALL, repeat=2):
        if i == j:
            continue
        key = (i % N, j % N, i // N == j // N)
        if key not in allowed:
            allowed[key] = [
                sum(1 << k for k, b in enumerate(lines) if compatible(i, j, a, b))
                for a in lines
            ]

    def search(left, domains):
        if not left:
            yield tuple(lines[x.bit_length() - 1] for x in domains)
            return
        i = min(left, key=lambda z: domains[z].bit_count())
        rest = left - {i}
        choices = domains[i]
        while choices:
            bit = choices & -choices
            choices -= bit
            d = domains.copy()
            d[i] = bit
            for j in rest:
                d[j] &= allowed[i % N, j % N, i // N == j // N][bit.bit_length() - 1]
                if not d[j]:
                    break
            else:
                yield from search(rest, d)

    yield from search(set(ALL), [(1 << len(lines)) - 1] * (2 * N))


def profiles(data, extensions, ordinary):
    low, high = data[:N], data[N:]
    generic = tuple(g + y for g, (_, y) in zip(G, high)) + tuple(
        x + g for g, (_, x) in zip(G, low)
    )
    points = set()
    for x in ordinary:
        possible = [{row[-1] for row in extensions[t] if row[:N] == x} for t in low]
        for y in ordinary:
            if all(c in opts for c, opts in zip(y, possible)) and all(
                y + c in extensions[t] for t, c in zip(high, x)
            ):
                points.add(x + y)
    return generic, points


def single(x, j):
    start = (j // N) * N
    return x[j] != "3" and x[start : start + N].count("3") == N - 1


def forget(x, j):
    return x[:j] + "*" + x[j + 1 :] if single(x, j) else x


def switch_test(states):
    """Only one pass, so every possible replacement is tried in the original list."""
    groups = defaultdict(list)

    def key(g, j):
        return j, tuple(forget(row, j) for t, row in enumerate(g) if t != j)

    for g, points in states:
        for j in ALL:
            groups[key(g, j)].append(points)
    for g, points in states:
        replacements = [groups[key(g, j)] for j in ALL]

        def can_switch(x, choices):
            for j in ALL:
                if not single(x, j):
                    continue
                rev = x[:j] + str(3 - int(x[j])) + x[j + 1 :]
                if not any(rev in new for new in choices[j]):
                    return False
            return True

        keep = {x for x in points if can_switch(x, replacements)}
        if not set(g) <= keep:
            continue
        if all(
            any((x[i] == "3") != (x[j] == "3") for x in keep)
            for start in (0, N)
            for i, j in combinations(range(start, start + N), 2)
        ):
            yield g, keep


def labels(x):
    return tuple(4 if i >= N and c == "3" else int(c) for i, c in enumerate(x))


def triangle(c, b, a):
    if max(a, b, c) <= 2:
        return c == b != a
    if min(a, b, c) >= 3:
        return c != b or c == a
    return True


def witnesses(g, points):
    """Remove edges without a witness and rows without their required edges."""
    edges = {
        (x, y, c)
        for x, y, c in product(points, points, range(1, 5))
        if all(triangle(c, b, a) for a, b in zip(x, y))
    }
    while True:
        alive = {x for x in points if all((x, y, c) in edges for y, c in zip(g, x))}
        if not set(g) <= alive:
            return False
        new = {
            (x, y, c)
            for x, y, c in edges
            if x in alive
            and y in alive
            and all(
                any((x, z, a) in edges and (y, z, b) in edges for z in alive)
                for a, b in product(range(1, 5), repeat=2)
                if triangle(c, b, a)
            )
        }
        if new == edges:
            return True
        edges = new


def possible_middle(g):
    """One contact suffices. Assign the twelve generic labels to its middle."""
    j = next(k for k in range(N, 2 * N) if g[0][k] < 3 or g[k][0] < 3)

    def extend(marks):
        i = len(marks)
        if i == 2 * N:
            return True
        x = g[i]
        for a in range(1, 5):
            if (a == 3 and x[j] == 4) or (a == 4 and x[0] == 3):
                continue
            if a < 3 and a in (x[0], x[j]):
                continue
            if all(
                triangle(x[h], b, a) and triangle(g[h][i], a, b)
                for h, b in enumerate(marks)
            ) and extend([*marks, a]):
                return True
        return False

    return extend([])


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    extensions, ordinary = read_extensions(sys.stdin)
    states = [profiles(t, extensions, ordinary) for t in pairs(extensions)]
    small = list(switch_test(states))
    passed = 0
    for g, points in small:
        g = tuple(map(labels, g))
        if witnesses(g, set(map(labels, points))):
            passed += 1
            assert not possible_middle(g)
    print(
        "Paired tables",
        len(states),
        "after switches",
        len(small),
        "after witnesses",
        passed,
        "after returns",
        0,
    )
    assert (len(states), len(small), passed) == (1620, 6, 3)


if __name__ == "__main__":
    main()
