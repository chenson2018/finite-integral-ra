"""Restrictions on unpaired probes under absence of constant rectangles."""

import json
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import R, A, bad, replay, sampling


def signs():
    side = [2, -2, 0, -2, 0, 2, 0, 2, 0]
    children = [(0, 1, 1), (0, 3, -1)]
    returns = [(0, 1, 2, 1), (0, 3, 4, -1), (5, 1, 6, -1), (7, 3, 8, 1)]
    witnesses = [(4, 3, -1, 1), (8, 3, 1, 1), (8, 3, -1, -1)]
    witnesses.extend((6, 1, a, b) for a, b in product(R, repeat=2))
    f, e = sampling(side, returns, children, witnesses)
    for h, l, p, d in ((0, 1, 5, 1), (0, 3, 7, -1)):
        for i, j, r in [
            (h, l, d),
            (l, h, 2),
            (p, h, d),
            (h, p, 2),
            (p, l, -d),
            (p, p + 1, 2),
            (l, p + 1, -2),
        ]:
            f.append([e(i, j, r)])
    return f


def groups(sign, dual):
    ends = [2, -2, 2, -2, 2, -2] if dual else [2, -2, 2, 2, -2, 2]
    side = ends + [0] * 4
    edges = []
    for h, l, p, d in [(0, 1, 2, 1), (3, 4, 5, sign)]:
        edges.extend(
            [(h, l, d), (l, h, side[h]), (p, l, -d), (p, h, d), (h, p, side[h])]
        )
    returns = [(0, 1, 6, 1), (2, 1, 7, -1)]
    if dual:
        returns.extend([(4, 3, 8, -sign), (4, 5, 9, sign)])
    else:
        returns.extend([(3, 4, 8, sign), (5, 4, 9, -sign)])
    children = []
    for i, d in [(0, -1), (1, 1), (3, -sign), (4, sign)]:
        j = len(side)
        side.extend([-side[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j + 1, d) if side[i] == 2 else (j, i, j + 1, -d))
    witnesses = [
        (i, j, a, b)
        for h, l, w, d in returns
        for i, j in ((h, w), (w, l))
        for a, b in product(R, repeat=2)
    ]
    f, e = sampling(side, returns, children, witnesses)
    for h, l, w, d in (returns[1], returns[3]):
        f.append([e(h, w, 2)])
        f.append([e(l, w, -2)])
    for i, j, d in edges:
        f.append([e(i, j, d)])
    for h, d in ((0, 1), (3, sign)):
        for l, b in enumerate(side):
            if b == -side[h]:
                f.append([e(l, h, side[h]), e(h, l, b)])
                f.append([-e(l, h, -d)])
                f.append([-e(h, l, -d)])
    if not dual and sign == 1:
        f.append([e(i, j, d) for (i, j), d in product([(1, 4), (2, 5)], R)])
    return f


def incoming():
    side = [2, -2, 2, -2, 2, 0, 0, 0, 0]
    returns = [(0, 1, 5, 1), (2, 1, 6, -1), (0, 3, 7, -1), (4, 3, 8, -1)]
    children = []
    edges = [
        (0, 1, 1),
        (1, 0, 2),
        (2, 1, -1),
        (1, 6, -2),
        (2, 6, 2),
        (2, 0, 1),
        (0, 2, 2),
        (0, 3, -2),
        (3, 4, -1),
        (4, 3, -1),
        (3, 0, 1),
    ]
    witnesses = [(7, 3, 1, 1), (7, 3, 1, -1), (7, 3, -1, -1), (11, 12, -1, -1)]
    for i, r in [(0, -1), (9, -1), (1, 1)]:
        j = len(side)
        side.extend([-side[i], 0])
        children.append((i, j, r))
        returns.append((i, j, j + 1, r) if side[i] == 2 else (j, i, j + 1, -r))
    k = len(side)
    w = k + 1
    side.extend([-2, 0])
    x = len(side) + len(witnesses)
    edges.extend([(x, k, -1), (x, w, 2)])
    f, e = sampling(side, returns, children, witnesses, overlap=True, extra=1)
    for i, j, r in edges:
        f.append([e(i, j, r)])
    for i, j in [(x, 0), (k, 9)]:
        for col, r in product(range(k), A):
            f.append([-e(j, col, r), e(i, col, r)])
    for a, b, c in bad:
        if a == 2:
            for i in range(len(side)):
                f.append([-e(k, i, b), -e(w, i, c)])
        if b == 2:
            for i in range(x + 1):
                f.append([-e(i, w, a), -e(i, k, c)])
    return f


def problems():
    yield "signs", signs()
    for dual, s in product([False, True], R):
        yield ("ends" if dual else "component") + str(s), groups(s, dual)
    yield "incoming", incoming()


if __name__ == "__main__":
    data = json.loads((HERE / "uniform.json").read_text())
    for name, f in problems():
        indices, p = data[name]
        if not replay([f[i] for i in indices], p):
            raise ValueError("Invalid certificate")
        print(name, len(f), len(indices), len(p))
