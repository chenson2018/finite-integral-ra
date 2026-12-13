"""Exclude three parallel components covering both ends."""

from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "alignment"))
from aligned import A, R, bad

V = range(3)
BLUE = (2, -2)
CLASSES = tuple(product(BLUE, V))
LATER = {
    d: [(a, b) for a, b in product(A, repeat=2) if (d, b, a) not in bad] for d in (1, 2)
}


def matrices():
    """Simultaneously permute the indices and reverse either colour."""
    result = set()
    for off in product(A, repeat=6):
        w = [[off[2 * i + j - int(i < j)] if i != j else None for j in V] for i in V]
        if any((w[i][j], w[j][k], w[i][k]) in bad for i, j, k in permutations(V)):
            continue
        for diag in product(BLUE, repeat=3):
            for i in V:
                w[i][i] = diag[i]
            result.add(
                min(
                    tuple(
                        tuple(w[i][j] * (r if w[i][j] in R else b) for j in p)
                        for i in p
                    )
                    for r, b in product((1, -1), repeat=2)
                    for p in permutations(V)
                )
            )
    return sorted(result)


def permit(X, Y, d):
    x, i = X
    y, j = Y
    if d in R and (x[i] == y[i] or x[j] == y[j]):
        return False
    return all((d, b, a) not in bad for a, b in zip(x, y))


def target(X, Y, d):
    """Extra rules when Y is sampled last at its end."""
    x, _ = X
    y, j = Y
    end = y[j]
    if d in R:
        return x[j] not in (d, end) and all(r != d or s == -end for r, s in zip(x, y))
    return d == end and x[j] != -end


def profiles(w):
    for x in product(A, repeat=3):
        if any((x[i], w[i][j], x[j]) in bad for i, j in product(V, repeat=2)):
            continue
        for i in V:
            if x[i] not in BLUE:
                continue
            # Necessary target classes for both signs at either end.
            if all(
                any(q not in (b, d) and (x[i] != -b or j == i) for j, q in enumerate(x))
                for b, d in product(BLUE, R)
            ):
                yield x, i


def survives(w, deep):
    P = list(profiles(w))
    rows = set(range(len(P)))

    def cls(i):
        x, k = P[i]
        return x[k], k

    middles = [{i for i, (x, k) in enumerate(P) if x == row} for row in w]
    ends = {
        c: {i for i, (x, k) in enumerate(P) if cls(i) == c and x.count(x[k]) == 1}
        for c in CLASSES
    }
    edges = {
        (i, d): sum(1 << j for j in rows if permit(P[i], P[j], d))
        for i, d in product(rows, A)
    }

    def search(S, E, D, must):
        def present(i, j, d):
            return (D[i, d] >> j) & 1

        def ordered(i, j, d):
            return present(i, j, d) and target(P[i], P[j], d)

        def conflict(i, j):
            return not any(ordered(i, j, d) for d in (cls(j)[0], 1, -1))

        def incompatible(i, j):
            a, k = cls(i)
            b, l = cls(j)
            if a == b and k != l:
                return False
            labels = R if a == -b and k == l else (b,)
            return all(not present(i, j, d) for d in labels)

        while True:
            changed = False
            if deep:
                for i in S:
                    for d in (1, 2):
                        bits = D[i, d]
                        while bits:
                            j = (bits & -bits).bit_length() - 1
                            bits &= bits - 1
                            if any(not D[i, a] & D[j, b] for a, b in LATER[d]):
                                D[i, d] &= ~(1 << j)
                                D[j, -d] &= ~(1 << i)
                                changed = True

            if any(not (B & S) for B in middles):
                return False
            for G in E.values():
                for i in list(G):
                    if (
                        i not in S
                        or any(incompatible(i, j) or incompatible(j, i) for j in must)
                        or any(all(incompatible(i, j) for j in H) for H in E.values())
                    ):
                        G.remove(i)
                        changed = True
                if not G:
                    return False
            if any(j not in E[cls(j)] for j in must):
                return False

            for i in list(S):
                x, k = P[i]
                if (
                    any(not any(present(i, j, x[l]) for j in middles[l] & S) for l in V)
                    or any(conflict(i, j) for j in must)
                    or any(all(conflict(i, j) for j in G) for G in E.values())
                    or any(
                        not any(
                            ordered(i, j, d)
                            for l in V
                            if x[k] == b or k == l
                            for j in E[b, l]
                        )
                        for b, d in product(BLUE, R)
                    )
                ):
                    S.remove(i)
                    changed = True

            # If one side always sees the specified opposite mark, use three colours.
            if any(
                all(x[k] != a or x[(k + u) % 3] == -a for x, k in (P[i] for i in S))
                for u in (1, 2)
                for a in BLUE
            ):
                return False
            if not changed:
                break
            active = sum(1 << j for j in S)
            for key in D:
                D[key] &= active

        if not deep:
            return True
        pool = set.union(*E.values())

        def score(j):
            return sum(conflict(i, j) for i in S) + sum(
                incompatible(i, j) or incompatible(j, i) for i in pool
            )

        j = max(pool, key=score)
        if not score(j):
            return True
        if j in must:
            raise ValueError("inconsistent branch")
        if search(S.copy(), {k: g.copy() for k, g in E.items()}, D.copy(), must | {j}):
            return True
        E[cls(j)].remove(j)
        return search(S, E, D, must)

    return search(rows, ends, edges, set())


if __name__ == "__main__":
    all_cases = matrices()
    left = [w for w in all_cases if survives(w, False)]
    final = [w for w in left if survives(w, True)]
    print(len(all_cases), len(left), len(final))
    if final:
        raise ValueError("unresolved cases")
