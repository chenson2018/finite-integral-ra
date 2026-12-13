"""Exclude six high supports under uniqueness of a high target of each red sign."""

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "tails"))
from one import G, sign_matrices
from six_rows import verify

MASKS = [195, 255, 0, 60, 255, 0, 60, 255, 4095, 60, 0, 972, 192]
TABLE = [
    ("333231", "ce1d72"),
    ("333312", "dceffb"),
    ("331323", "2dc7e1"),
    ("233133", "efbcfd"),
    ("312333", "bfdfce"),
    ("123333", "172edc"),
]


def check_table():
    """Check the entries used in the hand proof, including their rotations."""
    e = ["312333", "233133", "333312"]
    m = ["333231", "331323", "123333"]
    allowed = {
        (x, y): int(digit, 16)
        for x, row in TABLE
        for (y, _), digit in zip(TABLE, row, strict=True)
    }
    assert {x for x, _ in TABLE} == set(e + m)
    assert all(x[1:3] in ("12", "33") for x in e)

    # The permutation (1 3 4)(2 0 5) increments the suffixes of E and M.
    rotation = (5, 3, 0, 4, 1, 2)
    columns = list(range(6))
    for i in range(3):
        def rotate(x):
            return "".join(x[c] for c in columns)

        assert tuple(rotate(G[c]) for c in columns) == G
        assert rotate(e[i]) == e[0] and rotate(m[i]) == m[0]
        assert allowed[m[i], m[(i + 1) % 3]] == 1
        assert allowed[m[i], m[(i + 2) % 3]] == 2
        assert allowed[m[i], e[i]] & 12 == 4
        assert allowed[m[i], e[(i + 2) % 3]] & 1 == 0
        columns = [rotation[c] for c in columns]


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    verify()
    matrices = list(sign_matrices())
    assert len(matrices) == 13 and matrices[8] == G
    text = "".join(" ".join(g) + "\n" for g in matrices)
    with tempfile.TemporaryDirectory() as tmp:
        executable = Path(tmp) / "single"
        subprocess.run(
            ["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", ROOT / "single.cpp",
             "-o", executable],
            check=True,
        )
        output = subprocess.check_output([executable], input=text, text=True)

    expected = []
    for i, (matrix, mask) in enumerate(zip(matrices, MASKS, strict=True)):
        if mask == 4095:
            expected.extend([["first", "8", "4095", "72", "15"],
                             ["second", "8", "4095", "27", "6"]])
            expected.extend([x, row] for x, row in TABLE)
        expected.append(["end", str(i), str(mask), *matrix])
    print(output, end="")
    assert [line.split() for line in output.splitlines()] == expected
    check_table()
    print("Verified the six profiles and the edge restrictions for the hand proof.")


if __name__ == "__main__":
    main()
