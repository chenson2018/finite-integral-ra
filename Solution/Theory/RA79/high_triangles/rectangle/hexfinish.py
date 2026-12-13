"""Exclude the remaining six-cycle by ordinary profiles on eight classes."""
from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import A, R, bad, replay, sampling

SIDE = (2, 2, 2, -2, -2, -2, 2, -2)
MATRICES = (
    ("<-++>-", "<<<-+>", "<+<>-+", "-+<>>+", "<-++>-", "+<->>>"),
    ("<-<+>-", "<<<-+>", "-+<>-+", "-+<>-+", "<-+>>-", "+<->>>"),
)
EXTERNAL = ("+<->>>", "<<<-+>")
TABLES = [tuple(tuple(A["+-<>".index(c)] for c in row)
                for row in m + EXTERNAL) for m in MATRICES]


def problem():
    facts = [(6, 8, 2), (7, 8, -2)]
    returns = [(6, 7, 8, 0)]
    for i, j in product(range(3), repeat=2):
        d = 1 if i == j else -1 if (i - j) % 3 == 1 else -2
        facts.extend([(i, j + 3, d), (j + 3, i, -d)])
        if d in R:
            t = 8 + len(returns)
            returns.append((i, j + 3, t, d))
            facts.extend([(i, t, 2), (j + 3, t, -2)])
    for i in (6, 7):
        for j in range(6):
            facts.append((i, j, TABLES[0][i][j]))
            if SIDE[i] != SIDE[j]:
                facts.append((j, i, SIDE[i]))
    witnesses = [(i, m, d, r) for h, l, m, _ in returns
                 for i in (h, l) for d, r in product(R, repeat=2)]
    f, e = sampling(SIDE + (0,) * 7, returns, [], witnesses)
    for i, j, d in facts:
        f.append([e(i, j, d)])
    for i, j in ((6, 7), (7, 6), (1, 6), (5, 7)):
        f.append([-e(i, j, SIDE[j])])
    # Two different signed hits in the same class at a common end.
    for i, j in ((0, 2), (1, 0), (2, 1), (4, 3), (5, 4), (3, 5)):
        for x, y, d in product(range(15 + len(witnesses)), range(15), R):
            f.append([-e(x, i, 1), -e(y, j, -1), -e(x, y, d)])
            f.append([-e(y, i, 1), -e(x, j, -1), -e(x, y, d)])
    for t in TABLES:
        f.append([-e(i, j, t[i][j]) for i, j in product(range(6), repeat=2)])
    return f


def profiles(t):
    # A profile records all possible labels to the probes of each class.
    rows = [()]
    for i, b in enumerate(SIDE):
        options = [s for k in (1, 2, 3) for s in combinations((*R, b), k)]
        rows = [x + (s,) for x in rows for s in options
                if all((d, t[i][j], r) not in bad and
                       (i >= 6 or (r, t[j][i], d) not in bad)
                       for j in range(min(i, 6)) for d, r in product(s, x[j]))]

    def allowed(x):
        if any(d in x[6] for d in R) and any(d in x[7] for d in R):
            return False
        for b, d in product((2, -2), R):
            if not any(d in s for s, a in zip(x, SIDE) if a == b):
                return False
        # Both blue comparisons can be realized at one crossing.
        for i, j in product(range(3), range(3, 6)):
            if t[i][j] in R and 2 in x[i] and -2 in x[j]:
                if not any(all(t[k][i if SIDE[k] == 2 else j] in R
                               for k in range(8) if d in x[k]) for d in R):
                    return False
        return True

    return [x for x in rows if allowed(x)]


def close(rows):
    def compatible(x, y, d):
        for s, t in zip(x, y):
            if any(all((d, b, a) in bad for b in t) for a in s):
                return False
            if any(all((d, b, a) in bad for a in s) for b in t):
                return False
        return True

    pairs = {(x, d): {y for y in rows if compatible(x, y, d)}
             for x in rows for d in A}
    counts = []
    while True:
        counts.append(sum(map(len, pairs.values())))
        remove = []
        for (x, d), ys in pairs.items():
            for y in ys:
                if any((d, b, a) not in bad and pairs[x, a].isdisjoint(pairs[y, b])
                       for a, b in product(A, repeat=2)):
                    remove.append((x, d, y))
        if not remove:
            if counts[-1]:
                raise ValueError("Surviving comparisons")
            return counts
        for x, d, y in remove:
            pairs[x, d].remove(y)


if __name__ == "__main__":
    indices, proof = json.loads((HERE / "hexfinish.json").read_text())
    clauses = problem()
    if not replay([clauses[i] for i in indices], proof):
        raise ValueError("Invalid certificate")
    print(len(clauses), len(indices), len(proof))
    for t in TABLES:
        rows = profiles(t)
        print(len(rows), *close(rows))
