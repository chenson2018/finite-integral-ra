"""Two pairs per ordered colour pair suffice to cover reciprocal comparisons."""

import gzip
import json
from itertools import permutations
from pathlib import Path

from staircase import checked, generate

CASES = {
    "alternating": ((1, -1, 1), (1, 2, 4, 7, 9, 10), [(6, 1, -1, 1)]),
    "early": ((1, -1, -1), (4, 7, 8, 11), [(6, 4, 1, -1)]),
    "late": ((1, 1, -1), (5, 6, 8, 11), [(3, 1, -1, 1)]),
    "constant": ((1, 1, 1), (1, 2, 5, 6, 9, 10),
                 [(h, k + 1, -1, 1) for h, k in permutations((0, 3, 6), 2)]),
}


def problem(case, indices=None):
    return generate(*CASES[case], separated=False, overlap=True, indices=indices)


if __name__ == "__main__":
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        proofs = json.load(handle)
    for case in CASES:
        indices, hints = proofs[case]
        n, f = problem(case, indices)
        if not all(c and all(type(x) is int and x for x in c) for c in hints):
            raise ValueError("Invalid clause")
        if not checked(f, hints):
            raise ValueError("Invalid conflict proof")
        print(case, n, len(f), len(hints))
