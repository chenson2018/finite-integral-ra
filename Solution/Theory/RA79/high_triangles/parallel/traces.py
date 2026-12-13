"""Binary rank at most three on pairwise blue high probes."""
from functools import lru_cache
import gzip
from itertools import combinations, permutations, product
import json
from pathlib import Path

from turns import A, R, replay, sampling


@lru_cache(None)
def canonical(rows):
    """Reorder columns, sort rows, and remember the column order."""
    return min((tuple(sorted("".join(r[j] for j in p) for r in rows)), p)
               for p in permutations(range(len(rows[0]))))


def reduced(n):
    words = ["".join(bits) for bits in product("01", repeat=n) if "1" in bits]
    for rows in combinations(words, n):
        cols = set(zip(*rows))
        if len(cols) == n and ("0",) * n not in cols and canonical(rows)[0] == rows:
            yield rows


def independent(rows):
    span = {0}
    for word in rows:
        v = int(word, 2)
        if v in span:
            return False
        span |= {x ^ v for x in span}
    return True


def restrictions(rows, tables):
    """Possible ordered low signs on each triple, using every row triple."""
    out = {}
    for cols in combinations(range(len(rows[0])), 3):
        for subset in combinations(rows, 3):
            sub, p = canonical(tuple("".join(r[j] for j in cols) for r in subset))
            if sub not in tables:
                continue
            order = [cols[i] for i in p]
            translated = set()
            for text in tables[sub]:
                signs = dict(zip(permutations(order, 2), text))
                translated.add("".join(signs[pair] for pair in permutations(cols, 2)))
            out.setdefault(cols, translated.copy()).intersection_update(translated)
    return out


class Selection:
    """Retain only the clauses used in the proof."""
    def __init__(self, indices):
        self.count = 0
        self.indices = set(indices)
        self.kept = {}

    def append(self, row):
        if self.count in self.indices:
            self.kept[self.count] = row
        self.count += 1


def problem(rows, allowed, selected):
    n = len(rows)
    sides = [2] * n + [-2] * n
    roots = range(2 * n)
    facts = [(i, j, 2) for i, j in permutations(range(n), 2)]
    returns = []
    witnesses = []
    for i, row in enumerate(rows):
        for j, bit in enumerate(row, n):
            if bit == "0":
                facts.append((i, j, -2))
                continue
            w = len(sides)
            sides.append(0)
            returns.append((i, j, w, 0))
            facts.extend([(i, w, 2), (j, w, -2)])
            for a, b in product(R, R):
                witnesses.extend([(i, w, a, b), (w, j, a, b)])
    children = []
    for i, d in product(roots, R):
        j = len(sides)
        sides.extend([-sides[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if sides[i] == 2 else (j, i, j + 1, -d))
    f, e = sampling(sides, returns, children, witnesses, sink=selected)
    for i, j, d in facts:
        f.append([e(i, j, d)])
    for i, b in enumerate(sides):
        if b:
            for j, c in enumerate(sides):
                if c == -b:
                    f.append([-e(i, j, c), e(j, i, b)])
    for i, j, d in children:
        f.append([-e(i, j, sides[j])])
        for k in (i, j):
            f.append([-e(i, j, -d), e(k, j + 1, sides[k])])

    # Fresh variables select possible strings of ordered low labels.
    var = 4 * len(sides) * (len(sides) + len(witnesses))
    for cols, options in allowed.items():
        selectors = []
        for text in sorted(options):
            var += 1
            selectors.append(var)
            for (i, j), c in zip(permutations(cols, 2), text):
                f.append([-var, e(n + i, n + j, A["+-<>".index(c)])])
        f.append(selectors)
    if n == 4:
        # Fix the sign of the first red mixed entry by red reversal.
        f.append([e(0, n + rows[0].index("1"), 1)])
    return f, e


def triple_problem(rows, strings, selected):
    f, e = problem(rows, {}, selected)
    for text in strings:
        if len(text) != 6:
            raise ValueError("Invalid projection")
        f.append([-e(i, j, A["+-<>".index(c)])
                  for (i, j), c in zip(permutations(range(3, 6), 2), text)])
    return f


def coherent(allowed):
    """Can projected strings on different triples agree on shared entries?"""
    triples = sorted(allowed, key=lambda cols: len(allowed[cols]))

    def search(k, signs):
        if k == len(triples):
            return True
        cols = triples[k]
        for text in allowed[cols]:
            new = dict(zip(permutations(cols, 2), text))
            if all(signs.get(pair, d) == d for pair, d in new.items()):
                if search(k + 1, signs | new):
                    return True
        return False

    return search(0, {})


def verify():
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        projected, proofs = json.load(handle)

    def check(rows, allowed):
        indices, hints = proofs["".join(rows)]
        f = Selection(indices)
        if len(rows) == 3:
            triple_problem(rows, allowed, f)
        else:
            problem(rows, allowed, f)
        if not replay([f.kept[i] for i in indices], hints):
            raise ValueError("Invalid certificate")
        print("/".join(rows), f.count, len(indices), len(hints))

    tables = {}
    for rows in reduced(3):
        table = projected["".join(rows)]
        check(rows, table)
        tables[rows] = table

    count = 0
    tested = 0
    for rows in reduced(4):
        if independent(rows):
            count += 1
            allowed = restrictions(rows, tables)
            if coherent(allowed):
                check(rows, allowed)
                tested += 1
    print("Rank four", count, tested)

    words = ["".join(bits) for bits in product("01", repeat=3) if "1" in bits]
    for rows in combinations(words, 6):
        if coherent(restrictions(rows, tables)):
            raise ValueError("Six possible traces")
    if coherent(restrictions(("100", "101", "110", "111"), tables)):
        raise ValueError("Four possible traces sharing a column")


if __name__ == "__main__":
    verify()
