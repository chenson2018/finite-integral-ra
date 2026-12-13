"""Exclusion of nine high classes using upper and lower incidences."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from graphs import graphs

HIGH = frozenset(range(9))


@lru_cache(None)
def small(indices):
    return [frozenset(t) for r in (1, 2) for t in combinations(indices, r)]


def row_options(N, active, a):
    """P and Q are high targets of a generic sample and its splitter.
    U is the set of active low targets of the splitter.
    """
    for U in small(active - N[a]):
        outside = {i for i in HIGH if not N[i] <= N[a] | U}
        if len(outside) > 4:
            continue
        for P in small(HIGH - {a}):
            missing = outside - P
            if len(missing) <= 2:
                for Q in small(HIGH - P):
                    if missing <= Q:
                        yield P, Q, U


def column_options(N, k):
    """At a fixed low k choose all the sets B_ik together."""
    incoming = frozenset(i for i in HIGH if k in N[i])
    loops = {i for i in incoming if len(N[i]) == 1}
    choices = [
        [B for B in small(incoming) if i in B and loops <= B] for i in sorted(incoming)
    ]
    return list(product(*choices))


def splitter_test(rows, columns):
    """Enforce support between the two lists of options."""
    changed = True
    while changed:
        changed = False
        for k in columns:
            for a in HIGH:
                pairs = columns[k]
                allowed = set()
                keep = []
                for option in rows[a]:
                    P, Q, U = option
                    if k in U:
                        keep.append(option)
                        allowed.update(range(len(pairs)))
                        continue
                    supported = False
                    for j, vector in enumerate(pairs):
                        if all(a in B or B <= P or B <= Q for B in vector):
                            supported = True
                            allowed.add(j)
                    if supported:
                        keep.append(option)
                if not keep:
                    return False
                if len(keep) < len(rows[a]):
                    rows[a] = keep
                    changed = True
                if len(allowed) < len(pairs):
                    columns[k] = [v for j, v in enumerate(pairs) if j in allowed]
                    changed = True
    return True


def path_support(choices, columns):
    @lru_cache(None)
    def supported(pair, generic, low):
        if len(pair) == 1:
            return True
        i, j = pair
        for R, S in product(choices[i], choices[j]):
            if all(
                k in low
                or any(
                    all(
                        generic in B
                        or i in B
                        or j in B
                        or B <= pair
                        or B <= R
                        or B <= S
                        for B in vector
                    )
                    for vector in options
                )
                for k, options in columns.items()
            ):
                return True
        return False

    return supported


def path_test(rows, columns):
    """Test both the generic row and its ordinary splitter as centres
    of red two-step paths to later high samples.
    """
    while True:
        choices = [{P for P, _, _ in rows[a]} for a in HIGH]

        supported = path_support(choices, columns)
        changed = False
        for a in HIGH:
            keep = [
                (P, Q, U)
                for P, Q, U in rows[a]
                if supported(P, a, frozenset()) and supported(Q, None, U)
            ]
            if not keep:
                return False
            if len(keep) < len(rows[a]):
                changed = True
                rows[a] = keep
        if not changed:
            return True


def test(N):
    active = frozenset().union(*N)
    # Every generic sample and its splitter must account for all but
    # at most four indices through their low targets.
    for X in set(N):
        if not any(
            sum(Y <= X.union(U) for Y in N) >= 5 for U in combinations(active - X, 2)
        ):
            return 0
    rows = [list(row_options(N, active, a)) for a in HIGH]
    columns = {k: column_options(N, k) for k in active}
    if not splitter_test(rows, columns):
        return 1
    if not path_test(rows, columns):
        return 2
    return 3


if __name__ == "__main__":
    counts = Counter()
    for N in graphs(9, 12):
        code = test(N)
        counts[code] += 1
        if code == 3:
            print(["".join(map(str, X)) for X in N], flush=True)
    print(counts)
    assert counts == {0: 31702, 1: 1121, 2: 155}
