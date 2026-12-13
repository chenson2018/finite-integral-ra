"""Enumerate the ten high indices as edges on their active low targets."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def loopless(degrees):
    """List loopless multigraphs of the given degree sequence up to symmetry."""
    n = len(degrees)
    edges = []
    history = [[] for _ in degrees]
    remaining = list(degrees)

    def fill(i):
        if i == n:
            yield tuple(edges)
            return
        if not remaining[i]:
            yield from fill(i + 1)
            return

        # Vertices with the same degree and adjacency to earlier vertices
        # can be permuted to sort their multiplicities from i.
        groups = {}
        for j in range(i + 1, n):
            if remaining[j]:
                key = (degrees[j], tuple(history[j]))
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
            if sum(v for j, v in row) != remaining[i]:
                continue
            # Any four-set containing the endpoints needs degree sum >=12.
            if any(degrees[i] + degrees[j] < 4 for j, v in row):
                continue
            for j, v in row:
                remaining[j] -= v
                history[j].append((i, v))
                edges.extend([(i, j)] * v)
            yield from fill(i + 1)
            for j, v in row:
                remaining[j] += v
                history[j].pop()
                del edges[-v:]

    yield from fill(0)


def graphs():
    # A looped vertex supports just two loops. Put these vertices last.
    for loops in range(6):
        for n in range(11 - loops):
            for deg in combinations_with_replacement(range(1, 5), n):
                if sum(deg) != 20 - 4 * loops:
                    continue
                for edges in loopless(deg[::-1]):
                    yield edges + tuple(
                        (j, j) for j in range(n, n + loops) for _ in range(2)
                    )


def signatures(neighbours, active, a):
    # For a generic sample of high a and a splitter, take six rows
    # missing both high target sets. Their low targets lie in the union
    # of the low targets of the sample and of the splitter.
    X = neighbours[a]
    for extra in combinations(active - X, 2):
        S = X.union(extra)
        inside = [i for i, N in enumerate(neighbours) if N <= S]
        for six in combinations(inside, 6):
            yield frozenset((i, k) for i in six if i != a for k in X & neighbours[i])


def possible(options):
    # A demanded mark at (i,k) cannot simultaneously be demanded by
    # a distinct high row. Only one round of pair tests is necessary.
    return all(
        any(
            all(
                any(sig.isdisjoint(other) for other in opts)
                for b, opts in enumerate(options)
                if a != b
            )
            for sig in choices
        )
        for a, choices in enumerate(options)
    )


def check():
    count = dense = kept = 0
    for graph in graphs():
        count += 1
        neighbours = list(map(frozenset, graph))
        active = frozenset().union(*neighbours)
        assert 5 <= len(active) <= 10
        options = []
        for a in range(10):
            choices = set(signatures(neighbours, active, a))
            if not choices:
                break
            options.append(choices)
        if len(options) != 10:
            continue
        dense += 1
        if not possible(options):
            continue
        kept += 1
        print(" ".join(str(i) + str(j) for i, j in graph))
        sizes = Counter(neighbours)
        assert all(v in (2, 4) for v in sizes.values())
        # Every multiplicity-two target set has at most six internal
        # edges after adjoining any two low vertices.
        for X, v in sizes.items():
            if v == 2:
                for extra in combinations(active - X, 2):
                    assert sum(N <= X.union(extra) for N in neighbours) <= 6
        # No third distinct target set is covered by the union of two.
        for X, Y in combinations(sizes, 2):
            assert all(not Z <= X | Y for Z in set(sizes) - {X, Y})
    print(count, dense, kept)
    assert dense == 110 and kept == 8


if __name__ == "__main__":
    check()
