"""Exclude the remaining six-cycle by ordinary profiles on eight classes."""
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parallel"))
from turns import A, R, bad

SIDE = (2, 2, 2, -2, -2, -2, 2, -2)
MATRICES = (
    ("<-++>-", "<<<-+>", "<+<>-+", "-+<>>+", "<-++>-", "+<->>>"),
    ("<-<+>-", "<<<-+>", "-+<>-+", "-+<>-+", "<-+>>-", "+<->>>"),
)
EXTERNAL = ("+<->>>", "<<<-+>")
TABLES = [tuple(tuple(A["+-<>".index(c)] for c in row)
                for row in m + EXTERNAL) for m in MATRICES]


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
