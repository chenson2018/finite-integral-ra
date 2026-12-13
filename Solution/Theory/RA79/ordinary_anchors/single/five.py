"""Exclude five high supports when each ordinary red sign determines one high target."""

import subprocess
import tempfile
from collections import defaultdict
from itertools import permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
def configure(n):
    """The four-class driver shares the high matrix and ordinary profile tests."""
    global V, PROFILES, HITS
    V = range(n)
    PROFILES = [
        "".join(x)
        for x in product("123", repeat=n)
        if x.count("3") < n and max(x.count("1"), x.count("2")) <= 1
    ]
    HITS = {x: frozenset(i for i in V if x[i] != "3") for x in PROFILES}


configure(5)
REVERSE = str.maketrans("12", "21")


def singleton(x):
    return len(HITS[x]) == 1


def compatible(x, y, c):
    shared = HITS[x] & HITS[y]
    if c == "3" or not shared:
        return True
    return (not singleton(x) and not singleton(y)
            and all(x[i] != y[i] == c for i in shared))


def orbit(g):
    for p in permutations(V):
        rows = tuple("".join(g[i][j] for j in p) for i in p)
        yield rows
        yield tuple(x.translate(REVERSE) for x in rows)


def matrices():
    """One representative per signed matrix, in lexicographic order."""
    edges = {(x, y, c) for x in PROFILES for y in PROFILES for c in "123"
             if compatible(x, y, c)}

    def assign(g):
        i = len(g)
        if i == len(V):
            yield g
            return
        for x in PROFILES:
            if x[i] == "3" and all(
                (x, y, x[j]) in edges and (y, x, y[i]) in edges
                for j, y in enumerate(g)
            ):
                yield from assign(g + (x,))

    seen = set()
    representatives = []
    count = 0
    for g in assign(()):
        count += 1
        if g not in seen:
            representatives.append(g)
            seen.update(orbit(g))
    print("Labelled matrices", count, "orbits", len(representatives), flush=True)
    assert count == len(seen)
    assert (count, len(representatives)) == {4: (6444, 156), 5: (819580, 3515)}[len(V)]
    return representatives


def wall(g, x, h):
    """Return from H_h to an ordinary point of profile x."""
    assert h in HITS[x]
    # Reached rows have mark 4. A controlled hit reached in blue must
    # also have mark 4, since neither red sign there is possible.
    active = {x}
    while True:
        reached = {
            y for i, y in enumerate(g)
            if h in HITS[y] and any(z[i] == "3" for z in active)
            and (singleton(y) or any(g[j][h] == "3" for j in HITS[y] - {h}))
        }
        if reached <= active:
            break
        active.update(reached)
    inside = {i for i in V if g[i][h] == "3" and any(y[i] == "3" for y in active)}
    for i in inside:
        # The mark at row i is red. All constraints on its sign must agree.
        forced = {g[i][j].translate(REVERSE) for j in HITS[g[i]] if g[j][h] == "3"}
        forced.update(g[i][j].translate(REVERSE) for j in inside if g[i][j] != "3")
        forced.update(g[j][i] for j in inside if g[j][i] != "3")
        if len(forced) > 1:
            return False
    return True


def initial(g):
    # A double hit at row i fixes both signed targets. Missing j from
    # their rows and from row i forces containment A_j ⊆ A_i.
    parent = {}
    for i, x in enumerate(g):
        if singleton(x):
            continue
        for j in set(V) - {i} - HITS[x]:
            if all(g[k][j] == "3" for k in HITS[x]):
                if parent.setdefault(j, i) != i or i in parent or j in parent.values():
                    return set()
    return {
        x for x in PROFILES
        if all(j not in HITS[x] or i in HITS[x] for j, i in parent.items())
        and all(compatible(x, y, x[i]) for i, y in enumerate(g))
        and all(wall(g, x, h) for h in HITS[x])
    }


def usable(g, rows):
    """Generic profiles must occur and the supports must be different."""
    return set(g) <= rows and all(
        any((i in HITS[x]) != (j in HITS[x]) for x in rows)
        for i in V for j in range(i)
    )


def key(g, i):
    # Replacing i may change row i and the sign at singleton hits of i.
    return (i, tuple(x.replace("2", "1") if HITS[x] == {i} else x
                     for j, x in enumerate(g) if j != i))


def replacements(states):
    possible = defaultdict(set)
    for g in states:
        for rows in orbit(g):
            for i in V:
                possible[key(rows, i)].add(rows[i])
    return possible


def covers(g, options):
    for i, x in enumerate(g):
        if singleton(x):
            j, = HITS[x]
            # Only indices witnessed outside A_i are required here.
            need = set().union(*(HITS[y] for y in g if i not in HITS[y]))
            remaining = need - {j} - HITS[g[j]]
            if not any(remaining <= HITS[z] for z in options[j]):
                return False
    return True


def run(executable, mode, states):
    possible = replacements(states)
    cases = []
    lines = []
    for g, rows in states.items():
        options = [possible[key(g, i)] for i in V]
        assert all(g[i] in options[i] for i in V)
        if not covers(g, options):
            continue
        cases.append(g)
        fields = list(g)
        for group in [rows, *options]:
            fields.extend([str(len(group)), *sorted(group)])
        lines.append(" ".join(fields) + "\n")
    result = subprocess.check_output([executable, mode], input="".join(lines), text=True)
    remaining = {}
    rows = set()
    index = 0
    for line in result.splitlines():
        fields = line.split()
        if fields[0] in ("first", "second"):
            assert int(fields[1]) == index
        elif fields[0] == "end":
            g = cases[index]
            assert int(fields[1]) == index and tuple(fields[3:]) == g
            if int(fields[2]) == (1 << (2 * len(V))) - 1:
                assert rows and rows <= states[g]
                if usable(g, rows):
                    remaining[g] = rows
                elif mode == "full":
                    print("Indistinguishable supports on", *sorted(rows), flush=True)
            else:
                assert not rows
            index += 1
            rows = set()
        else:
            assert fields[0] in HITS and fields[0] not in rows
            rows.add(fields[0])
    assert index == len(cases) and not rows
    print(mode, "input", len(states), "after covers", len(cases),
          "survive", len(remaining), flush=True)
    return remaining


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    states = {}
    for g in matrices():
        rows = initial(g)
        if usable(g, rows):
            states[g] = rows
    print("After walls and tail forcing", len(states), flush=True)
    assert len(states) == 428
    with tempfile.TemporaryDirectory() as tmp:
        executable = Path(tmp) / "five"
        subprocess.run(
            ["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-DHIGH_COUNT=5",
             ROOT / "single.cpp", "-o", executable],
            check=True,
        )
        for mode in ("high", "first", "high", "full"):
            while True:
                new = run(executable, mode, states)
                if mode != "high" or new == states:
                    states = new
                    break
                states = new
    assert not states
    print("Excluded five high supports.")


if __name__ == "__main__":
    main()
