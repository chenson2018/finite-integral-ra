"""Exclude a reciprocal five-cycle by ten simultaneous mixed returns.

Run with Python 3.10 or later. No external packages are needed.
"""

from collections import deque
from functools import cache
from itertools import product

# The two neighbours of i are i+1 and i-1 modulo five.
# A return lists its high index and the sign from high to low.
RETURNS = list(product(range(5), (1, 2)))
LABELS = (1, 2, 3, 4)


def triangle(a, b, c):
    """Labels i to j, j to k and i to k, respectively."""
    if max(a, b, c) <= 2:
        return a == b and a != c
    if min(a, b, c) >= 3:
        return a != b or a == c
    return True


def bit(a):
    return 1 << (a - 1)


def mask(values):
    return sum(bit(a) for a in set(values))


def labels(m):
    return [a for a in LABELS if m & bit(a)]


def five_cycle():
    high = [[(1, 2) if (j - i) % 5 in (1, 4) else (3,) for j in range(5)]
            for i in range(5)]
    # A row with opposite signs exists by the signed-tail argument.
    high[0][1] = (1,)
    high[0][4] = (2,)
    return high


def problem(high, returns):
    size = len(high)
    n = size + 2 * len(returns)
    vertices = range(n)

    def var(i, j):
        return n * i + j

    initial = [mask(LABELS)] * (n * n)
    rules = []

    def allow(i, j, values):
        initial[var(i, j)] &= mask(values)

    for i, j in product(vertices, repeat=2):
        if j < size:
            allow(i, j, (1, 2, 3))  # high sampled last
        elif (j - size) % 2 == 0:
            allow(i, j, (1, 2, 4))  # low sampled last
        if i == j:
            allow(i, j, (3, 4))
        if i < size and j < size:
            allow(i, j, high[i][j])

    for i, j, k in product(vertices, repeat=3):
        rules.append(((var(i, j), var(j, k), var(i, k)), triangle))

    def coupled(i, j, d):
        # Insert the jointly sampled pair i,j before or after k.
        for k in vertices:
            rules.append(((var(k, i), var(k, j)), lambda a, c: triangle(a, d, c)))
            rules.append(((var(i, k), var(j, k)), lambda c, b: triangle(d, b, c)))

    for q, (i, d) in enumerate(returns):
        low = size + 2 * q
        middle = low + 1
        coupled(i, low, d)
        coupled(i, middle, 3)
        coupled(middle, low, 3)

        # Signed neighbours far above or below the cut.
        for j in range(size):
            for k in range(size):
                if 3 in high[j][k]:
                    continue
                trio = var(j, middle), var(j, k), var(k, middle)
                rules.append((trio, lambda a, b, c: a != b or c == 4))
        for p, (j, sign) in enumerate(returns):
            pair = var(j, middle), var(size + 2 * p, middle)
            rules.append((pair, lambda a, b, sign=sign: a != sign or b == 3))
    return initial, rules


@cache
def possibilities(masks, condition):
    """Project all allowed tuples to their separate coordinates."""
    rows = [r for r in product(*map(labels, masks)) if condition(*r)]
    return tuple(map(mask, zip(*rows))) if rows else None


def check(high, returns):
    initial, rules = problem(high, returns)
    lookup = [[] for _ in initial]
    for cells, condition in rules:
        for v in cells:
            lookup[v].append((cells, condition))
    activity = [0] * len(initial)
    nodes = 0

    def solve(domains, changed):
        nonlocal nodes
        nodes += 1
        todo = deque(changed)
        while todo:
            for cells, condition in lookup[todo.popleft()]:
                allowed = possibilities(tuple(domains[v] for v in cells), condition)
                if allowed is None:
                    for v in cells:
                        activity[v] += 1
                    return False
                for v, m in zip(cells, allowed):
                    if domains[v] & m != domains[v]:
                        domains[v] &= m
                        if not domains[v]:
                            return False
                        todo.append(v)

        left = [i for i, m in enumerate(domains) if m.bit_count() > 1]
        if not left:
            return True

        # Activity affects the order of branching only.
        def priority(v):
            return domains[v].bit_count(), -activity[v], -len(lookup[v])

        v = min(left, key=priority)
        for a in labels(domains[v]):
            child = domains.copy()
            child[v] = bit(a)
            if solve(child, [v]):
                return True
        return False

    if solve(initial, range(len(initial))):
        raise RuntimeError("a table survived")
    print("Probes", len(high) + 2 * len(returns), "nodes", nodes, "surviving tables", 0)


if __name__ == "__main__":
    check(five_cycle(), RETURNS)
