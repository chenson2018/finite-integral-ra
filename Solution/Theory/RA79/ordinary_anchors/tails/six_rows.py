"""Enumerate the unsigned six-support matrices using only the signed-tail rule."""

from itertools import combinations, permutations
import sys

N = 6
SHAPES = [
    (6, 9, 48, 48, 6, 9),
    (6, 12, 48, 17, 33, 10),
    (6, 12, 48, 17, 34, 9),
    (6, 12, 48, 5, 3, 24),
    (6, 12, 48, 5, 3, 18),
    (12, 5, 48, 20, 3, 17),
]


def parents(n, least=1):
    """Disjoint unions of stars on n indices, up to relabelling."""
    if not n:
        yield ()
    for k in range(least, n + 1):
        for p in parents(n - k, k):
            yield (-1,) + (0,) * (k - 1) + tuple(j + k if j >= 0 else -1 for j in p)


def families(parent):
    indices = range(len(parent))
    choices = [
        t
        for k in (1, 2)
        for t in combinations(indices, k)
        if all(parent[i] < 0 or parent[i] in t for i in t)
    ]
    start = [{t for t in choices if i not in t} for i in indices]
    need = [
        {t: set(indices) - {i} - set(t) - {j for j in indices if parent[j] == i}
         for t in start[i]}
        for i in indices
    ]

    def solve(possible, required):
        while True:
            before = sum(map(len, possible))
            for k in indices:
                for t in list(possible[k]):
                    missing = need[k][t]
                    i, j = t[0], t[-1]
                    # For a singleton, two rows of the same class may be used.
                    if not any(
                        not missing.difference(x, y)
                        for x in possible[i] for y in possible[j]
                    ):
                        possible[k].remove(t)
                    # For a pair, every combination of the two rows must work.
                    if t in required[k] and i != j:
                        for a, b in ((i, j), (j, i)):
                            possible[a] = {
                                x for x in possible[a]
                                if all(not missing.difference(x, y) for y in required[b])
                            }
            if any(not possible[i] or not required[i] <= possible[i] for i in indices):
                return
            if sum(map(len, possible)) == before:
                break

        undecided = [i for i in indices if possible[i] != required[i]]
        if not undecided:
            yield required
            return
        k = min(undecided, key=lambda i: (bool(required[i]), len(possible[i])))
        t = min(possible[k] - required[k])
        child = [r.copy() for r in required]
        child[k].add(t)
        yield from solve([r.copy() for r in possible], child)
        possible[k].remove(t)
        yield from solve(possible, required)

    yield from solve(start, [set() for _ in indices])


def verify():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    orbit = {}
    for i, shape in enumerate(SHAPES):
        for p in permutations(range(N)):
            matrix = tuple(
                sum(1 << j for j, b in enumerate(p) if shape[a] >> b & 1)
                for a in p
            )
            assert orbit.setdefault(matrix, i) == i
    seen = set()
    counts = []
    for parent in parents(N):
        count = 0
        for rows in families(parent):
            assert all(len(r) == 1 for r in rows)
            matrix = tuple(sum(1 << j for j in next(iter(r))) for r in rows)
            seen.add(orbit[matrix])
            count += 1
        counts.append(count)
    assert seen == set(range(len(SHAPES)))
    print("Unsigned families", *counts, file=sys.stderr)
    assert counts == [540, 48, 0, 12, 0, 0, 0, 10, 0, 0, 0]


if __name__ == "__main__":
    verify()
