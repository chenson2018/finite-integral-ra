"""Looped multigraphs with degree at most four and no isolated vertices."""

import sys
from itertools import combinations, combinations_with_replacement, product

LABELS = [(d, l) for d in (4, 3, 2, 1) for l in range(d // 2 + 1)]


def graphs(high, max_vertices):
    """A low vertex label gives degree and number of loops."""
    for n in range((high + 1) // 2, max_vertices + 1):
        for labels in combinations_with_replacement(LABELS, n):
            if sum(d for d, _ in labels) != 2 * high:
                continue
            yield from with_labels(high, labels)


def with_labels(high, labels):
    n = len(labels)
    edges = [frozenset([i]) for i, (_, l) in enumerate(labels) for _ in range(l)]
    remaining = [d - 2 * l for d, l in labels]
    history = [[] for _ in labels]

    def fill(i):
        if i == n:
            assert len(edges) == high
            yield tuple(edges)
            return
        if not remaining[i]:
            yield from fill(i + 1)
            return
        groups = {}
        for j in range(i + 1, n):
            if remaining[j]:
                key = labels[j], tuple(history[j])
                groups.setdefault(key, []).append(j)
        choices = []
        for group in groups.values():
            limit = min(remaining[i], remaining[group[0]])
            choices.append(
                [
                    tuple(zip(group, reversed(seq)))
                    for seq in combinations_with_replacement(
                        range(limit + 1), len(group)
                    )
                    if sum(seq) <= remaining[i]
                ]
            )
        for blocks in product(*choices):
            row = [(j, v) for block in blocks for j, v in block if v]
            if sum(v for _, v in row) != remaining[i]:
                continue
            for j, v in row:
                remaining[j] -= v
                history[j].append((i, v))
                edges.extend([frozenset([i, j])] * v)
            yield from fill(i + 1)
            for j, v in row:
                remaining[j] += v
                history[j].pop()
                del edges[-v:]

    yield from fill(0)


def emit(high, max_vertices):
    """Output low target sets as masks after the four-vertex test."""
    for edge in graphs(high, max_vertices):
        active = frozenset().union(*edge)
        if all(
            any(
                sum(Y <= X.union(U) for Y in edge) >= high - 4
                for U in combinations(active, 2)
            )
            for X in set(edge)
        ):
            print(*(sum(1 << i for i in X) for X in edge))


if __name__ == "__main__":
    high = int(sys.argv[1])
    emit(high, int(sys.argv[2]) if len(sys.argv) > 2 else high)
