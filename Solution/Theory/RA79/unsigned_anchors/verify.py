# Released under Apache 2.0 license as described in the file LICENSE.
"""Standalone unsigned anchored alternation verifier. Requires Python 3 and GNU C++17."""

import os
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations, product
from pathlib import Path

from six_classes import diagonals, lows, returns


def canon(G):
    N = range(len(G))
    for p in permutations(N):
        for d in (1, 2):
            if tuple(tuple((G[i][j] * d) % 3 for j in p) for i in p) < G:
                return False
    return True


def fits(x, G):
    # A partial diagonal matrix uses 0 for blue.
    return all(
        not a or not b or x[j] == 0 or a != b == x[j]
        for j, g in enumerate(G)
        for a, b in zip(x, g)
    )


def diag(n):
    Y = [
        x
        for x in product(range(3), repeat=n)
        if 0 < sum(v != 0 for v in x) and max(x.count(1), x.count(2)) <= 1
    ]

    def loop(G):
        i = len(G)
        if i == n:
            yield tuple(G)
            return
        for x in Y:
            if x[i] or any(x[k] and x[k] == g[k] for k in range(n) for g in G):
                continue
            if all(fits(y, G + [x]) for y in G + [x]):
                yield from loop(G + [x])

    gs = list(loop([]))
    print(n, len(gs))
    counts = Counter()
    norm = set()
    for G in gs:
        if canon(G):
            counts[sum(sum(x) > 0 and (x.count(0) == n - 1) for x in G)] += 1
            norm.add(G)
    print(counts)
    return "".join(str(G) + "\n" for G in sorted(norm))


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
    assert len(end) == (83 if n == 4 else 735)
    print("One-sided survivors", n, sorted(R), flush=True)
    assert R
    return [R[i] for i in sorted(R)]


def flip(s):
    return s.translate(str.maketrans("12", "21"))


def strings(G):
    return tuple("".join(map(str, p)).replace("4", "3") for p in G)


def make6(G):
    rows = {}
    for t in range(3):
        for J in lows(G, t):
            K = strings(J)
            rows["".join(x[-1] for x in K[:-1]), K[-1][:-1]] = None
    return strings(G), rows, None


def both(A):
    G, R, E = A
    yield A
    yield (
        tuple(map(flip, G)),
        {
            (flip(u), flip(v)): None if X is None else set(map(flip, X))
            for (u, v), X in R.items()
        },
        None if E is None else frozenset((flip(x), flip(y), flip(c)) for x, y, c in E),
    )


def arrow(x, y):
    return all(
        a == "3"
        or b == "3"
        or (
            a == "2"
            and b == "1"
            and x.count("3") < len(x) - 1
            and y.count("3") < len(y) - 1
        )
        for a, b in zip(x, y)
    )


# r and s describe two distinct opposite-end generic probes.
# Store the unique blue label to a column as '3' in Python.
# The ordinary edge table E retains both actual blue directions.
def compatible(A, r, s, c, d):
    _, R, E = A
    _, v = r
    _, z = s
    if R[r] is not None and z + d not in R[r]:
        return False
    if R[s] is not None and v + c not in R[s]:
        return False
    if E is not None and (
        (v, z, "4" if c == "3" else c) not in E
        or (z, v, "4" if d == "3" else d) not in E
    ):
        return False
    return (c != "1" and d != "2" or arrow(v, z)) and (
        c != "2" and d != "1" or arrow(z, v)
    )


# Add low columns in order, retaining every high-column option
# still compatible with the chosen entries of both mixed blocks.
def matrices(A, B):
    H, RA, _ = A
    L, RB, _ = B
    n = len(H)
    m = len(L)

    def match(k, sel, C, D):
        if k == m:
            yield tuple(lst[0][1] for lst in C), tuple(v for u, v in sel)
            return
        for r in D[k]:
            u, v = r
            F = [
                [p for p in C[i] if p[1][k] == u[i] and p[0][k] == v[i]]
                for i in range(n)
            ]
            if any(not p for p in F):
                continue
            T = [
                (
                    [s for s in D[j] if compatible(A, r, s, L[k][j], L[j][k])]
                    if j > k
                    else D[j]
                )
                for j in range(m)
            ]
            if any(not p for p in T):
                continue
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    F[i] = [
                        p
                        for p in F[i]
                        if any(compatible(B, p, q, H[i][j], H[j][i]) for q in F[j])
                    ]
                    if not F[i]:
                        break
                if not F[i]:
                    break
            if any(not p for p in F):
                continue
            yield from match(k + 1, sel + [r], F, T)

    yield from match(0, [], [list(RB)] * n, [list(RA)] * m)


# For each possible mixed probe, precompute the bitset of ordinary
# profiles whose projection to that probe and the other end is allowed.
def calc(A, B):
    H, RA, EA = A
    L, RB, EB = B
    X = sorted({x for x, _, _ in EA})
    Y = sorted({x for x, _, _ in EB})
    W = [x + y for x in X for y in Y]
    n = len(H)
    m = len(L)
    U = {
        k: [
            sum(1 << z for z, p in enumerate(W) if p[:n] + p[n + j] in Q)
            for j in range(m)
        ]
        for k, Q in RA.items()
    }
    V = {
        k: [sum(1 << z for z, p in enumerate(W) if p[n:] + p[i] in Q) for i in range(n)]
        for k, Q in RB.items()
    }
    return W, U, V


def paired(data, n, m):
    for i, A in enumerate(data[n]):
        for j, b in enumerate(data[m]):
            if n == m and i > j:
                continue
            for t, B in enumerate(both(b)):
                H = A[0]
                L = B[0]
                if m != 6:
                    W, U, V = calc(A, B)
                for C, D in matrices(A, B):
                    assert m != 6, "Unexpected mixed matrix involving six"
                    rows = list(map("".join, zip(H, C))) + list(map("".join, zip(D, L)))
                    mask = (1 << len(W)) - 1
                    for z, g in enumerate(D):
                        mask &= U["".join(x[z] for x in C), g][z]
                    for z, g in enumerate(C):
                        mask &= V["".join(x[z] for x in D), g][z]
                    Z = []
                    while mask:
                        bit = mask & -mask
                        mask -= bit
                        Z.append(W[bit.bit_length() - 1])
                    yield " ".join(map(str, [n, m, i, j, t, *rows, len(Z), *Z])) + "\n"


def check6():
    allG = list(diagonals())
    for G in allG[:8]:
        # Every low pair must be available. Test the mixed contacts from H first.
        assert any(
            not any(
                all(any(returns(J, h, J[h][6])) for h in (2 * t, 2 * t + 1))
                for J in lows(G, t)
            )
            for t in range(3)
        )
    # Internal swaps place the first two signs in standard order.
    return [make6(G) for G in allG[8:10]]


def run(jobs):
    os.chdir(Path(__file__).resolve().parent)
    with (
        tempfile.TemporaryDirectory() as tmp,
        ThreadPoolExecutor(max_workers=jobs) as workers,
    ):

        def compile_cpp(name, src, *flags):
            out = tmp + "/" + name
            subprocess.run(
                ["g++", "-O3", "-std=c++17", "-march=native", *flags, src, "-o", out],
                check=True,
            )
            return out

        def check_one(n):
            prog = compile_cpp("one" + str(n), "one.cpp", "-DN=" + str(n))
            text = diag(n)

            def part(r):
                return subprocess.run(
                    [prog, str(r), str(jobs)],
                    input=text,
                    stdout=subprocess.PIPE,
                    text=True,
                    check=True,
                ).stdout

            return read(n, "".join(workers.map(part, range(jobs))))

        data = {4: check_one(4), 5: check_one(5), 6: check6()}
        prog = compile_cpp("both", "both.cpp")

        def check_batch(lines):
            p = subprocess.run(
                [prog], input="".join(lines), text=True, capture_output=True, check=True
            )
            assert not p.stdout, p.stdout[:500]
            counts = list(map(int, p.stderr.split()))
            assert counts[0] == 0 and sum(counts) == len(lines)
            return counts

        for n, m in [(4, 6), (5, 6), (5, 5), (4, 5), (4, 4)]:
            totals = [0] * 10
            pending = []
            batch = []

            def collect(pending=pending):
                nonlocal totals
                totals = [a + b for a, b in zip(totals, pending.pop(0).result())]

            for line in paired(data, n, m):
                batch.append(line)
                if len(batch) == 100:
                    pending.append(workers.submit(check_batch, batch))
                    batch = []
                if len(pending) > 3 * jobs:
                    collect()
            if batch:
                pending.append(workers.submit(check_batch, batch))
            while pending:
                collect()
            print("Paired cases", n, m, sum(totals), totals, flush=True)
        subprocess.run([sys.executable, "sixsix.py"], check=True)
        print("All excluded.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
