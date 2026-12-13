"""Check the single-end four-support reduction and the paired low projections."""

import subprocess
import tempfile
from collections import defaultdict
from itertools import permutations, product
from pathlib import Path

import five as high

ROOT = Path(__file__).resolve().parent
V = range(4)
# The rows in the two displayed matrices are all double hits.
LEFT = ("3123", "1332", "1332", "2313")
RIGHT = ("3231", "2313", "3231", "3123")
DOUBLE = set(LEFT + RIGHT)


def norm(x):
    """Ignore the sign at a singleton hit only."""
    return x.replace("2", "1") if high.singleton(x) else x


def signature(g):
    return tuple(map(norm, g))


def turn(x, p, reverse):
    row = "".join(x[j] for j in p)
    return row.translate(high.REVERSE) if reverse else row


def expand(states):
    """Collect the matrices and ordinary rows for every signature and labelling."""
    result = defaultdict(dict)
    for g, rows in states.items():
        for p in permutations(V):
            for reverse in [False, True]:
                matrix = tuple(turn(g[j], p, reverse) for j in p)
                profiles = {turn(x, p, reverse) for x in rows}
                result[signature(matrix)][matrix] = profiles
    return result


def canonical(f):
    return min(
        tuple(tuple(sorted(norm(turn(x, p, reverse)) for x in f[j])) for j in p)
        for p in permutations(V) for reverse in [False, True]
    )


def families(matrices):
    """All nonempty row sets whose full Cartesian product is present."""
    choices = [(i, x) for i in V for x in sorted({g[i] for g in matrices})]

    def extend(f, start):
        yield canonical(f)
        for k in range(start, len(choices)):
            i, x = choices[k]
            if x <= f[i][0]:
                continue
            # The old product has already passed. Check its new slice.
            if all(g[:i] + (x,) + g[i + 1:] in matrices for g in product(*f)):
                yield from extend(f[:i] + (f[i] + (x,),) + f[i + 1:], k + 1)

    return sorted({f for g in matrices for f in extend(tuple((x,) for x in g), 0)})


def covers(f):
    all_rows = set().union(*f)
    for i in V:
        need = set().union(*(high.HITS[x] for x in all_rows if x[i] == "3"))
        for r in f[i]:
            if high.singleton(r):
                j, = high.HITS[r]
                for t in f[j]:
                    missing = need - {j} - high.HITS[t]
                    if not any(missing <= high.HITS[s] for s in f[j]):
                        return False
    return True


def intersect(states):
    """Each actual normalized ordinary profile occurs for every signature."""
    result = {}
    for f, matrices in states.items():
        rows = {t: set() for t in product(*f)}
        for g, profiles in matrices.items():
            rows[signature(g)].update(norm(x) for x in profiles)
        common = set.intersection(*rows.values())
        if not set().union(*f) <= common:
            continue
        reduced = {g: {x for x in profiles if norm(x) in common}
                   for g, profiles in matrices.items()}
        live = {g: profiles for g, profiles in reduced.items() if high.usable(g, profiles)}
        if live:
            result[f] = live
    return result


def fewest(_f, matrices):
    # Test a signature with few matrices, including every possible signing.
    groups = defaultdict(list)
    for g in sorted(matrices):
        groups[signature(g)].append(g)
    return min(groups.values(), key=lambda c: (len(c), sum(len(matrices[g]) for g in c), c))


def check(executable, states, mode, select):
    lines = []
    cases = []
    for f, matrices in states.items():
        for g in select(f, matrices):
            assert g in matrices
            cases.append((f, g))
            fields = list(g)
            for group in [matrices[g], *[{x for x in high.PROFILES if norm(x) in t} for t in f]]:
                fields.extend([str(len(group)), *sorted(group)])
            lines.append(" ".join(fields) + "\n")
    output = subprocess.check_output([executable, mode, "family"],
                                     input="".join(lines), text=True)
    result = {f: dict(matrices) for f, matrices in states.items()}
    index = 0
    rows = set()
    flags = {}
    for line in output.splitlines():
        s = line.split()
        if s[0] == "exceptions":
            flags[cases[index]] = tuple(map(int, s[1:]))
        elif s[0] in ("first", "second"):
            assert int(s[1]) == index
        elif s[0] == "end":
            f, g = cases[index]
            assert int(s[1]) == index and tuple(s[3:]) == g
            if int(s[2]) == 255:
                assert rows and rows <= states[f][g]
                if high.usable(g, rows):
                    result[f][g] = rows
                else:
                    del result[f][g]
            else:
                assert not rows
                del result[f][g]
            index += 1
            rows = set()
        else:
            assert s[0] in high.HITS and s[0] not in rows
            rows.add(s[0])
    assert index == len(cases) and not rows
    result = intersect(result)
    print(mode, len(cases), "matrices tested,", len(result), "families left", flush=True)
    return result, flags


def extra(f, matrices):
    if all(LEFT[i] in f[i] and RIGHT[i] in f[i] for i in V):
        return []
    return [g for g in matrices if signature(g) == ("3123", "3331", "1332", "3133")]


def reduce(executable):
    high.configure(4)
    states = {}
    for g in high.matrices():
        rows = high.initial(g)
        if high.usable(g, rows):
            states[g] = rows
    print("After walls and tail forcing", len(states), flush=True)
    for mode in ("high", "first", "high", "first"):
        while True:
            new = high.run(executable, mode, states)
            if mode != "high" or new == states:
                states = new
                break
            states = new
    assert len(states) == 36
    matrices = expand(states)
    choices = families(matrices)
    states = {
        f: {g: rows for t in product(*f) for g, rows in matrices[t].items()}
        for f in choices if covers(f)
    }
    print(len(choices), "families,", len(states), "after covers", flush=True)
    assert len(choices) == 328 and len(states) == 106
    states = intersect(states)
    while True:
        new, _ = check(executable, states, "high", lambda f, m: sorted(m))
        if new == states:
            break
        states = new
    states, _ = check(executable, states, "first", fewest)
    states, _ = check(executable, states, "full", extra)
    assert len(states) == 3
    states, flags = check(executable, states, "first", lambda f, m: [LEFT, RIGHT])
    assert len(states) == 3
    for f, matrices in states.items():
        for g in (LEFT, RIGHT):
            assert g in matrices and flags[f, g] == (0, 0)
            assert all(x in DOUBLE or high.singleton(x) for x in matrices[g])
    print("Verified low singleton profiles and purity for both matrices.", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    with tempfile.TemporaryDirectory() as tmp:
        executable = Path(tmp) / "four"
        subprocess.run(
            ["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-DHIGH_COUNT=4",
             ROOT / "single.cpp", "-o", executable], check=True,
        )
        reduce(executable)
        pair = Path(tmp) / "pair"
        subprocess.run(
            ["g++", "-std=c++17", "-O3", "-Wall", "-Wextra",
             ROOT / "pair.cpp", "-o", pair], check=True,
        )
        rows = [x for two in zip(LEFT, RIGHT, strict=True) for x in two]
        subprocess.run([pair], input=" ".join(rows) + "\n", text=True, check=True)
        print("Excluded four high supports.")


if __name__ == "__main__":
    main()
