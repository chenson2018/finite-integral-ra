"""Regenerate UnsignedFourConflict.lean using only the Python standard library.

Lean proves coverage and checks each certificate. The search below keeps only
the marked rows used in one proof of a contradiction for each array.
"""

from itertools import combinations, permutations, product
from pathlib import Path

I = range(4)
C = (1, 2, 3, 4)
PERMS = list(permutations(I))
BLOCKS = [tuple(zip(u, v)) for u, v in product(PERMS, repeat=2)]


def arrow(x, y):
    u, v = x
    r, s = y
    return u != r and v != s and u != s


def arrows(x, y):
    return arrow(x[0], y[0]) and arrow(x[1], y[1])


def labels(x, k):
    """Required labels from a point with profile x to generic profile k."""
    j = k % 4
    return [d for d, i in enumerate(x[k // 4], 1) if i == j] or [3 + k // 4]


def fits(x, grid):
    return all(
        arrows(x, grid[4 * k + u]) and arrows(grid[4 * k + v], x)
        for k, (u, v) in enumerate(x)
    )


def link(block, rows):
    return all(
        arrow(rows[i], rows[u]) and arrow(rows[v], rows[i])
        for i, (u, v) in enumerate(block)
    )


def diagonal(block):
    return (
        all(i not in block[i] for i in I)
        and all(i in block[j] or j in block[i] for i, j in combinations(I, 2))
        and link(block, block)
    )


def canonical(block):
    def rename(p):
        return tuple(tuple(p[k] for k in block[p.index(i)]) for i in I)

    return all(block <= rename(p) for p in PERMS)


def options(high, low_high, low, i):
    """Possible targets of high row i at the low end."""
    for slot in product(I, repeat=2):
        x = high[i], slot
        if all(
            (c != 1 or arrows(y, z)) and (c != 2 or arrows(z, y))
            for j, g in enumerate(zip(low_high, low))
            for y, z, k in [(x, g, j + 4), (g, x, i)]
            for c in labels(y, k)
        ):
            yield slot


def arrays():
    """Normalize HH by conjugacy and number lows by their first high target."""
    diagonal_blocks = [b for b in BLOCKS if diagonal(b)]
    for high in filter(canonical, diagonal_blocks):
        for low_high in BLOCKS:
            if not all(
                u == i and arrow(x, high[u]) and arrow(high[v], x)
                for i, x in enumerate(low_high)
                for u, v in [x]
            ):
                continue
            for low in diagonal_blocks:
                if not link(low, low_high):
                    continue
                choices = [options(high, low_high, low, i) for i in I]
                for high_low in product(*choices):
                    if link(high, high_low) and high_low in BLOCKS:
                        yield tuple(zip(high, high_low)) + tuple(zip(low_high, low))


def triangle(a, b, c):
    if max(a, b, c) <= 2:
        return a == b != c
    if min(a, b, c) >= 3:
        return a != b or a == c
    return True


# c labels x to y, and a,b label x to z and y to z, respectively.
PRODUCTS = {
    c: [(a, b) for a, b in product(C, repeat=2) if triangle(c, b, a)] for c in C
}


def decorations(x, e):
    h, l = e
    return [1, 2] + [3] * (l in x[1]) + [4] * (h in x[0])


def bits(mask):
    while mask:
        bit = mask & -mask
        mask -= bit
        yield bit.bit_length() - 1


def search(grid, turns, profiles):
    rows = [
        (x, r)
        for x in profiles
        for r in product(*(decorations(x, e) for e in turns))
    ]
    # Each entry is the set of possible destinations, encoded as a bit mask.
    edges = [[0] * 5 for _ in rows]
    for i, (x, r) in enumerate(rows):
        for j, (y, s) in enumerate(rows):
            for c in C:
                if (c == 1 and not arrows(x, y)) or (c == 2 and not arrows(y, x)):
                    continue
                if all(triangle(c, b, a) for a, b in zip(r, s)):
                    edges[i][c] |= 1 << j

    generic = {g: [i for i, (x, _) in enumerate(rows) if x == g] for g in grid}
    needs = {x: [(k, c) for k in range(8) for c in labels(x, k)] for x in profiles}
    targets = {
        (i, k, c): [j for j in generic[grid[k]] if edges[i][c] >> j & 1]
        for i, (x, _) in enumerate(rows)
        for k, c in needs[x]
    }
    tests = {
        (i, j, c): [(a, b, edges[i][a] & edges[j][b]) for a, b in PRODUCTS[c]]
        for (i, _, c), js in targets.items()
        for j in js
    }

    # Proof dependencies are row indices and uses of saturation. To rule out
    # a row, find one required label with no remaining endpoint. For each
    # candidate endpoint we can either cite its earlier exclusion or give a
    # product whose witnesses have already all been excluded.
    proofs = {}
    reasons = {}

    def merge(indices):
        return set().union(*(proofs[i] for i in indices))

    live = (1 << len(rows)) - 1
    while True:
        before = live
        for i, (x, _) in enumerate(rows):
            if i in proofs:
                continue
            best = None
            for k, c in needs[x]:
                used = set()
                challenges = []
                for j in targets[i, k, c]:
                    ways = [(proofs[j], None)] if j in proofs else []
                    for a, b, witnesses in tests[i, j, c]:
                        if not witnesses & live:
                            deps = merge(bits(witnesses)) | {(i, j, c, a, b)}
                            ways.append((deps, (rows[j][1], a, b)))
                    if not ways:
                        break
                    deps, reason = min(ways, key=lambda w: len(w[0]))
                    used |= deps
                    if reason:
                        challenges.append(reason)
                else:
                    if best is None or len(used) < len(best[0]):
                        best = used, (*rows[i], k, c, challenges)
            if best is not None:
                proofs[i] = best[0] | {i}
                reasons[i] = best[1]
                live ^= 1 << i
        if before == live:
            break

    roots = [
        (merge(js), g) for g, js in generic.items() if all(i in proofs for i in js)
    ]
    if not roots:
        return None
    used, root = min(roots, key=lambda p: len(p[0]))
    steps = [step for i, step in reasons.items() if i in used]
    return len(used), (turns, grid.index(root), steps)


def certificate(grid):
    turns = [
        (i, j)
        for i, j in product(I, repeat=2)
        if j in grid[i][1] or i in grid[j + 4][0]
    ]
    # If two profiles both miss the endpoints of a return, their marks
    # are red. A singleton target then immediately rules out both marks.
    for i, j in turns:
        for q, x in enumerate(grid):
            for low, (u, v) in enumerate(x):
                k = 4 * low + u
                if u == v and all(
                    i not in y[0] and j not in y[1] for y in (x, grid[k])
                ):
                    return ((i, j),), q, [(x, (d,), k, d, []) for d in (1, 2)]
    profiles = [x for x in product(product(I, repeat=2), repeat=2) if fits(x, grid)]
    for size in (1, 2):
        best = None
        for subset in combinations(turns, size):
            result = search(grid, subset, profiles)
            if result and (best is None or result[0] < best[0]):
                best = result
            if best and best[0] <= 3:
                break
        if best:
            return best[1]
    raise ValueError(grid)


def fmt(x):
    if isinstance(x, int):
        return str(x)
    return "(" + ",".join(map(fmt, x)) + ")"


def mark(r):
    return fmt(r if len(r) == 2 else r * 2)


def emit(i, grid):
    turns, root, steps = certificate(grid)
    rows = []
    for x, r, k, d, products in steps:
        tests = ",".join(f"({mark(s)},{a},{b})" for s, a, b in products)
        rows.append(f"({fmt(x)},{mark(r)},{k},{d},[{tests}])")
    high = ",".join(map(fmt, grid[:4]))
    low = ",".join(map(fmt, grid[4:]))
    proof = ",\n     ".join(rows)
    return f"""theorem rejected{i} : ¬ Feasible
    ![{high},
      {low}] := by
  exact Check.reject _ {fmt(turns[0])} {fmt(turns[-1])} {root}
    [{proof}] (by decide +kernel)

"""


header = """/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedFourCheck
public import Mathlib.Data.Fin.VecNotation

/-! # Exclusions of four-column arrays

Generated by `generate_unsigned_four.py`. The kernel checks every certificate
against the indicated array with the verifier in `UnsignedFourCheck.lean`.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd.Four

set_option linter.style.longLine false

"""
footer = """end RACatalog.S0N2.RA79.UnsignedEnd.Four
"""

if __name__ == "__main__":
    cases = list(arrays())
    assert len(cases) == 151
    text = "".join(emit(i, g) for i, g in enumerate(cases))
    Path(__file__).with_name("UnsignedFourConflict.lean").write_text(header + text + footer)
