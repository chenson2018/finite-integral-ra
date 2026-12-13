"""Fixed ordinary anchor if either end has four unsigned classes."""

import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, permutations, product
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


def read(n, logs):
    R = {}
    end = set()
    rows = {}
    X = []
    M = []
    for line in logs.splitlines():
        a = line.split()
        if a[0] == "low":
            key = "".join(x[-1] for x in a[1 : n + 1]).replace("4", "3"), a[n + 1][:-1]
            rows[key] = {x.replace("4", "3") for x in a[n + 3 :]}
        elif a[0] == "end":
            idx = int(a[1])
            assert idx not in end
            end.add(idx)
            if int(a[2]) == (1 << (2 * n)) - 1:
                G = tuple(a[3:])
                E = frozenset(
                    (x, y, str(c))
                    for x, m in zip(X, M)
                    for y, v in zip(X, m)
                    for c in range(1, 5)
                    if int(v, 16) >> (c - 1) & 1
                )
                R[idx] = (G, rows, E)
            rows = {}
            X = []
            M = []
        else:
            assert len(a) == 2
            X.append(a[0])
            M.append(a[1])
    assert n == 4 and end == set(range(156))
    print("One-sided survivors", n, sorted(R), flush=True)
    assert R
    return [R[i] for i in sorted(R)]


def red(x):
    return frozenset(i for i, c in enumerate(x) if c != "3")


def structure(survivors):
    hist = Counter()
    for G, R, E in survivors:
        doubles = set()
        for (a, b), Q in R.items():
            assert red(a) <= red(b)
            assert all(x[4] == "3" or not (red(x[:4]) & red(b)) for x in Q)
            if len(red(b)) == 2:
                doubles.add(red(b))
        assert all(not (r & s) for r, s in combinations(doubles, 2))
        if len(doubles) == 2:
            assert all(not red(a) for a, b in R if len(red(b)) == 2)
        hist[len(doubles)] += 1
    print("Numbers of possible double supports", hist, flush=True)
    assert hist == {0: 29, 1: 9, 2: 1}


def with_double():
    # A triple (a,b,d) counts hits at the first class only, at its
    # partner only, or at both. The first pair has a double hit.
    shared = [(0, 0, d) for d in range(1, 5)] + [(0, 1, 2), (1, 1, 1)]
    separate = [(1, 1, 0), (1, 2, 0), (2, 2, 0)]
    patterns = list(product(shared, separate)) + [((1, 1, 1), (1, 1, 1))]

    def pair(A, left):
        a, b, d = A
        # Permute the d low rows to put the 12 hits before the 21 hits.
        for t in range(d + 1):
            entries = ["10"] * a + ["01"] * b + ["12"] * t + ["21"] * (d - t)
            yield [e + "00" if left else "00" + e for e in entries]

    for A, B in patterns:
        if sum(A + B) < 4:
            continue
        for x, y in product(pair(A, True), pair(B, False)):
            yield f"0 {len(x) + len(y)} " + " ".join(x + y) + "\n"


def only_singletons(survivors):
    # Reverse blue and use the four known generic rows on the first side.
    # Within a fiber of size two, order the two low classes by hit sign.
    for m in range(4, 9):
        for G, R, E in survivors:
            for pairs in combinations(range(4), m - 4):
                rows = []
                start = 0
                for i, row in enumerate(G):
                    hit = "12" if i in pairs else "1"
                    suffix = "0" * start + hit
                    start += len(hit)
                    rows.append(row.replace("3", "0") + suffix.ljust(m, "0"))
                assert start == m
                yield f"1 {m} " + " ".join(rows) + "\n"


def check(prog, lines, workers):
    def batch(s):
        p = subprocess.run(
            [prog], input="".join(s), stdout=subprocess.PIPE, text=True, check=True
        )
        rows = p.stdout.splitlines()
        assert len(rows) == len(s)
        return rows

    lines = list(lines)
    batches = [lines[j : j + 4] for j in range(0, len(lines), 4)]
    outcomes = {m: Counter() for m in range(4, 9)}
    branches = 0
    index = 0
    for results in workers.map(batch, batches):
        for row in results:
            _mode, size, *_ = lines[index].split()
            code, count = map(int, row.split())
            assert 0 <= code < 9, lines[index]
            outcomes[int(size)][code] += 1
            branches += count
            index += 1
    assert index == len(lines)
    print("Checked", len(lines), "branches", branches, outcomes, flush=True)


def run(jobs):
    root = Path(__file__).resolve().parent
    with (
        tempfile.TemporaryDirectory() as tmp,
        ThreadPoolExecutor(max_workers=jobs) as workers,
    ):

        def compile_cpp(name):
            out = tmp + "/" + name
            subprocess.run(
                [
                    "g++",
                    "-O3",
                    "-std=c++17",
                    "-march=native",
                    str(root / (name + ".cpp")),
                    "-o",
                    out,
                ],
                check=True,
            )
            return out

        one = compile_cpp("one")
        inputs = diag(4)

        def part(r):
            return subprocess.run(
                [one, str(r), "156"],
                input=inputs,
                stdout=subprocess.PIPE,
                text=True,
                check=True,
            ).stdout

        survivors = read(4, "".join(workers.map(part, range(156))))
        structure(survivors)
        prog = compile_cpp("extensions")
        check(prog, with_double(), workers)
        check(prog, only_singletons(survivors), workers)
        print("All excluded.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
