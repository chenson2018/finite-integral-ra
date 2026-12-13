"""Ordinary profiles in the case of all six high types. Run with the compiled filter."""
from itertools import product
import subprocess
import sys

TYPES = ((0, 1), (1, 0), (1, 2), (2, 1), (2, 0), (0, 2))
I = range(6)
RED = (1, 2)
OTHER = (5, 2, 1, 4, 3, 0)  # same input, different output
LABELS = [tuple(r for r in (1, 2, 3) if m & (1 << (r - 1))) for m in range(8)]


def possible(p, signs):
    if not all(any(s in v for v in p) for s in RED):
        return False
    for i, (a, b) in enumerate(TYPES):
        for j, (c, d) in enumerate(TYPES):
            if b != c or p[i] == (3,) or p[j] == (3,):
                continue
            if any(s in p[i] and s in p[j] for s in RED):
                return False
            if a == d and 3 - signs[i] in p[i]:
                return False
    return True


def high_mask(i, signs, both):
    a, b = TYPES[i]
    d = signs[i]
    return tuple((3,) if c != b else (d,) if a == e else
                 (1, 2) if both else (3 - d,) for c, e in TYPES)


def high_marks(i, signs):
    a, b = TYPES[i]
    return tuple(3 if k == a else 4 if k == b else 3 - signs[i] for k, _ in TYPES)


def local(p, i, signs):
    """Allowed triples of marks on a fixed high, middle and low column.
    A zero for the low sign means this check does not use it.
    """
    k = TYPES[i][0]
    seen = {s for s in p[i] + p[OTHER[i]] if s in RED}
    for h in p[i]:
        if h != 3:
            yield h, 4, 0
        if h in (3, signs[i]) and len(seen) <= 1:
            yield h, 3, 3 - next(iter(seen)) if seen else 0
        for d in RED:
            if all(d not in p[j] or TYPES[j][1] == k for j in I):
                yield h, d, 0


def marks_ok(p, w, marks, wd):
    for i, (a, _) in enumerate(TYPES):
        for j, (b, _) in enumerate(TYPES):
            if b == (a + 1) % 3 and w[i] in RED and w[j] in RED:
                if w[i] != wd or w[j] != 3 - wd:
                    return False
        for d in p[i]:
            for s, t in zip(w, marks[i]):
                if d == 3 and s == 4 and t == 3:
                    return False
                if d in RED and s in RED and t in RED and (s, t) != (3 - d, d):
                    return False
    return True


def encode(p):
    return tuple(sum(1 << (r - 1) for r in v) for v in p)


def profiles(signs, wd):
    marks = [high_marks(i, signs) for i in I]
    high = {(high_mask(i, signs, both), marks[i]): 2 * i + both for i in I for both in (0, 1)}
    for p in product(LABELS[1:], repeat=6):
        if not possible(p, signs):
            continue
        for choices in product(*(local(p, i, signs) for i in I)):
            h, w, low = zip(*choices)
            if not marks_ok(p, w, marks, wd):
                continue
            g = high.get((p, w), -1)
            yield g, encode(p), h, w, low


def prune(rows, signs, exe):
    data = [' '.join(map(str, (len(rows), *signs)))]
    for g, p, h, w, low in rows:
        data.append(' '.join(map(str, (g, *p, *h, *w, *low))))
    out = subprocess.check_output([exe], input='\n'.join(data) + '\n', text=True)
    return {tuple(map(int, v.split())) for v in out.splitlines()}


def solve(ds, wd, exe):
    signs = tuple(s for d in ds for s in (d, 3 - d))
    rows = list(profiles(signs, wd))
    counts = [len(rows)]
    while rows:
        old = {p for _, p, *_ in rows}
        seen = prune(rows, signs, exe)
        keep = {p for p in old if all(p + h in seen for h in product(*(LABELS[v] for v in p)))}
        if len(set(ds)) == 1:
            keep = {p for p in keep if p[2:] + p[:2] in keep and p[4:] + p[:4] in keep}
        counts.append(len(keep))
        if keep == old:
            break
        rows = [v for v in rows if v[1] in keep]
    print(''.join(map(str, ds)), wd, *counts, flush=True)
    return {p for _, p, *_ in rows}


if __name__ == '__main__':
    for ds in ((1, 1, 2), (1, 1, 1)):
        for wd in RED:
            result = solve(ds, wd, sys.argv[1])
            for p in sorted(result):
                print(''.join(map(str, p)))
