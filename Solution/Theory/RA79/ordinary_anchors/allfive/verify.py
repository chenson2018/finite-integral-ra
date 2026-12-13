"""Fixed ordinary anchor for the five-by-five and five-by-six cases."""

import subprocess
import sys
import tempfile
from ast import literal_eval
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations, product
from pathlib import Path


def diag(n):
    Y = [
        x
        for x in product(range(3), repeat=n)
        if 0 < sum(v != 0 for v in x) and max(x.count(1), x.count(2)) <= 1
    ]

    def edge(x, y, c):
        if c == 0:
            return True
        for a, b in zip(x, y):
            if a * b == 0:
                continue
            if not (a != b == c):
                return False
            if x.count(0) == n - 1 or y.count(0) == n - 1:
                return False
        return True

    def loop(G):
        i = len(G)
        if i == n:
            yield tuple(G)
            return
        for x in Y:
            if x[i]:
                continue
            if all(edge(x, y, x[j]) and edge(y, x, y[i]) for j, y in enumerate(G)):
                yield from loop(G + [x])

    gs = set(loop([]))
    print("labelled", len(gs), flush=True)
    res = []
    while gs:
        G = gs.pop()
        res.append(G)
        for p in permutations(range(n)):
            for d in (1, 2):
                gs.discard(tuple(tuple((G[i][j] * d) % 3 for j in p) for i in p))
    print("norm", len(res), flush=True)
    return "".join(str(G) + "\n" for G in sorted(res))


def one_stage(run, matrices, full):
    rows = {}
    out = []
    current = 0
    args = ["full"] if full else []
    for line in run("one", [" ".join(row) + "\n" for row in matrices], *args):
        s = line.split()
        if s[0] == "low":
            _, a, b, *ordinary = s
            assert (a, b) not in rows
            rows[a, b] = ordinary
            continue
        assert s[0] == "end" and int(s[1]) == current
        if int(s[2]) == 31:
            out.append((matrices[current], rows))
        current += 1
        rows = {}
    assert current == len(matrices) and not rows
    print(
        "One low column",
        len(out),
        "matrices",
        sum(len(r) for g, r in out),
        "extensions",
        flush=True,
    )
    return out


def bits(a):
    return sum(1 << i for i, c in enumerate(a) if c != "4")


def masks(R):
    # Pick the nonempty columns of the high-to-low incidence matrix
    # in sorted order. used and double mark rows covered once or more,
    # respectively twice.
    allowed = sorted({bits(a) for a, b in R} - {0})

    def search(start, used, double, pattern):
        if used == 31:
            for m in (5, 6):
                if len(pattern) <= m and (
                    len(pattern) == m or any(not bits(a) for a, b in R)
                ):
                    yield pattern + (0,) * (m - len(pattern))
        if len(pattern) == 6:
            return
        for j in range(start, len(allowed)):
            mask = allowed[j]
            if not mask & double:
                yield from search(
                    j, used | mask, double | (used & mask), pattern + (mask,)
                )

    yield from search(0, 0, 0, ())


def mixed_data(data):
    for i, (G, R) in enumerate(data):
        patterns = list(masks(R))
        yield f"{i} " + " ".join(G) + f" {len(R)} {len(patterns)}\n"
        for (a, b), X in R.items():
            yield f"{a} {b} {len(X)} " + " ".join(X) + "\n"
        for pattern in patterns:
            yield f"{len(pattern)} " + " ".join(map(str, pattern)) + "\n"


def mixed_stage(run, data):
    current = 0
    states = {5: set(), 6: set()}
    for line in run("mixed", mixed_data(data)):
        s = line.split()
        if s[0] == "end":
            assert int(s[1]) == current
            current += 1
            continue
        i, m, *F = s
        assert int(i) == current and len(F) == 5
        T = tuple("".join(x) for x in zip(*sorted(zip(*F))))
        states[int(m)].add((current, T))
    assert current == len(data)
    return {n: sorted(v) for n, v in states.items()}


def turn(s, reverse):
    return s.translate(str.maketrans("12", "21")) if reverse else s


def norm(s):
    # On the opposite side a single red hit has no recorded sign.
    return s.replace("2", "1") if s.count("4") == len(s) - 1 else s


def replacements(data, states, G, T, i):
    # The row i can change. Outside it, the sole permitted change
    # in G is the sign at a singleton in column i. T is unchanged.
    possible = set()
    m = len(T[0])
    for index, U in states:
        H = data[index][0]
        for p in permutations(range(5)):
            for reverse in (False, True):
                if not all(
                    turn(H[p[j]][p[k]], reverse) == G[j][k]
                    or (
                        k == i
                        and G[j].count("3") == 4
                        and G[j][k] != "3"
                        and H[p[j]][p[k]] != "3"
                    )
                    for j in range(5)
                    if j != i
                    for k in range(5)
                ):
                    continue
                high = turn("".join(H[p[i]][p[k]] for k in range(5)), reverse)
                rows = [norm(turn(U[p[j]], reverse)) for j in range(5)]
                for q in permutations(range(m)):
                    if all(
                        rows[j][q[k]] == T[j][k]
                        for j in range(5)
                        if j != i
                        for k in range(m)
                    ):
                        low = "".join(rows[i][q[k]] for k in range(m))
                        possible.add(high + low.replace("4", "3"))
    assert G[i] + T[i].replace("4", "3") in possible
    return sorted(possible)


def projected(data, index, T, k):
    R = data[index][1]
    return [
        (b, Q)
        for (a, b), Q in R.items()
        if all(
            norm(x) == x
            and (
                a[j] == x[k]
                or (a[j] != "4" and x[k] != "4" and x.count("4") == len(x) - 1)
            )
            for j, x in enumerate(T)
        )
    ]


def paired_data(data, states, refine):
    for index, T in states:
        m = len(T[0])
        G = data[index][0]
        s = [
            f"1 {m} "
            + " ".join(
                (x + y).replace("3", "0").replace("4", "0") for x, y in zip(G, T)
            )
        ]
        for k in range(m):
            options = projected(data, index, T, k)
            assert options
            s.append(str(len(options)))
            for b, Q in options:
                s.append(f"{b} {len(Q)} " + " ".join(Q))
        for i in range(5):
            allowed = replacements(data, states, G, T, i) if refine else []
            s.append(f"{len(allowed)} " + " ".join(allowed))
        yield "\n".join(s) + "\n"


def paired_stage(run, data, states, refine):
    codes = list(
        map(int, run("paired", paired_data(data, states, refine), batch_size=12))
    )
    assert len(codes) == len(states)
    print("Paired", len(states), Counter(codes), flush=True)
    return [s for s, c in zip(states, codes) if c == 9]


def relative(data, states):
    # Apply the same surviving list to the other end. At both ends
    # the surviving generic rows are invariant modulo singleton signs.
    seen = set()
    for index, T in states:
        G = data[index][0]
        for i in range(5):
            assert len(replacements(data, states, G, T, i)) == 1
        allowed = [
            {
                norm(b.replace("3", "4")).replace("4", "3")
                for b, Q in projected(data, index, T, k)
            }
            for k in range(5)
        ]
        for index2, U in states:
            H = data[index2][0]
            for reverse in (False, True):
                for p in permutations(range(5)):
                    L = [
                        turn("".join(H[p[j]][p[k]] for k in range(5)), reverse).replace(
                            "3", "4"
                        )
                        for j in range(5)
                    ]
                    for q in permutations(range(5)):
                        D = []
                        for j in range(5):
                            low = norm(
                                turn("".join(U[p[j]][q[k]] for k in range(5)), reverse)
                            ).replace("4", "3")
                            if low not in allowed[j]:
                                break
                            D.append(low)
                        if len(D) == 5:
                            rows = tuple(x + y for x, y in zip(G, T)) + tuple(
                                x + y for x, y in zip(D, L)
                            )
                            if rows not in seen:
                                seen.add(rows)
                                yield " ".join(rows) + "\n"


def verify(run):
    high = [
        tuple("".join(str(c or 3) for c in row) for row in literal_eval(line))
        for line in diag(5).splitlines()
    ]
    initial = one_stage(run, high, False)
    data = one_stage(run, [g for g, r in initial], True)
    states = mixed_stage(run, data)
    for n in (5, 6):
        print("Opposite size", n, flush=True)
        states[n] = paired_stage(run, data, states[n], False)
        states[n] = paired_stage(run, data, states[n], True)
    assert not states[6]
    alignments = list(relative(data, states[5]))
    anchor = 0
    results = run("finish", alignments)
    assert len(results) == len(alignments)
    for i, line in enumerate(results):
        j, needed, survived = map(int, line.split())
        assert i == j and not survived
        anchor += needed
    print("Alignments", len(results), "checked with anchor", anchor, flush=True)
    print("All excluded.")


def run_all(jobs):
    root = Path(__file__).resolve().parent
    with (
        tempfile.TemporaryDirectory() as tmp,
        ThreadPoolExecutor(max_workers=jobs) as workers,
    ):

        def compile_cpp(name):
            subprocess.run(
                [
                    "g++",
                    "-O3",
                    "-std=c++17",
                    "-march=native",
                    str(root / (name + ".cpp")),
                    "-o",
                    tmp + "/" + name,
                ],
                check=True,
            )

        list(workers.map(compile_cpp, ["one", "mixed", "paired", "finish"]))

        def run(name, records, *args, batch_size=None):
            def part(rows):
                p = subprocess.run(
                    [tmp + "/" + name, *args],
                    input="".join(rows),
                    stdout=subprocess.PIPE,
                    text=True,
                    check=True,
                )
                return p.stdout.splitlines()

            if not batch_size:
                return part(records)
            rows = list(records)
            batches = [
                rows[j : j + batch_size] for j in range(0, len(rows), batch_size)
            ]
            return [line for results in workers.map(part, batches) for line in results]

        verify(run)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    run_all(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
