"""A square in the reduced graph must extend to a forbidden matrix."""
import gzip
import json
from pathlib import Path

from paths import MATRICES, problem, setup
from traces import Selection
from turns import A, replay


def verify(case, matrix, data):
    MATRICES[case] = matrix
    use, indices, hints = data
    f = problem(case, Selection(indices), use)
    if case == "leaf":
        n = len(setup(case)[0])
        for i, j in ((0, 3), (3, 0)):
            f.append([1 + 4 * (i * n + j) + A.index(2)])
    if not replay([f.kept[i] for i in indices], hints):
        raise ValueError("Invalid proof")
    print(case, len(use), f.count, len(indices), len(hints))


if __name__ == "__main__":
    with gzip.open(Path(__file__).with_suffix(".json.gz"), "rt") as handle:
        leaf, extension = json.load(handle)
    verify("leaf", ("1110", "1100", "1001", "0010"), leaf)
    verify("extension", ("11100", "11000", "10010", "00101"), extension)
