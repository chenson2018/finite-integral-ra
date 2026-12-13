"""Find all high matrices, check their projections, then print the unique residual table."""

import subprocess
import sys
from itertools import permutations, product

N = 6
SHAPES = [(6, 5, 48, 48, 5, 6), (6, 9, 48, 48, 6, 9), (12, 12, 48, 48, 3, 3)]
REVERSE = str.maketrans("12", "21")
G = ("312333", "233133", "333312", "333312", "312333", "233133")


def relabel(shape, p):
    return tuple(sum(1 << j for j, a in enumerate(p) if shape[i] >> a & 1) for i in p)


def signed(shape, orientation):
    rows = []
    for mask, bit in zip(shape, orientation):
        i, j = [k for k in range(N) if mask >> k & 1]
        row = ["3"] * N
        row[i] = str(1 + bit)
        row[j] = str(2 - bit)
        rows.append("".join(row))
    return tuple(rows)


def valid(g):
    for i, j, k in product(range(N), repeat=3):
        c, b, a = g[i][j], g[j][k], g[i][k]
        if "3" not in (c, b, a) and not c == b != a:
            return False
    return True


def permute(g, p):
    return tuple("".join(g[i][j] for j in p) for i in p)


def sign_matrices():
    for shape in SHAPES:
        group = [p for p in permutations(range(N)) if relabel(shape, p) == shape]
        pool = {signed(shape, z) for z in product(range(2), repeat=N)}
        pool = {g for g in pool if valid(g)}
        while pool:
            g = min(pool)
            yield g
            for p in group:
                w = permute(g, p)
                pool.discard(w)
                pool.discard(tuple(row.translate(REVERSE) for row in w))


def check(matrices, lines):
    masks = []
    residual = []
    rows = []
    for line in lines:
        fields = line.split()
        if fields[0] == "low":
            continue
        if fields[0] != "end":
            rows.append(fields[0])
            continue
        i, mask = map(int, fields[1:3])
        assert i == len(masks) and tuple(fields[3:]) == matrices[i]
        masks.append(mask)
        if mask == 4095:
            assert rows
            targets = {tuple(k for k, v in enumerate(x) if v != "3") for x in rows}
            if len(targets) > 3:
                residual.append(matrices[i])
            else:
                # Every same-target pair of ordinary profiles has no red edge.
                assert targets == {(0, 1), (2, 3), (4, 5)}
        rows = []
    assert len(masks) == len(matrices) == 18
    print("Contact masks", *masks, file=sys.stderr)
    assert residual == [G]
    assert permute(G, (1, 0, 3, 2, 5, 4)) == tuple(x.translate(REVERSE) for x in G)
    # With unsigned row supports invariant, changing just one high representative
    # could only reverse the two signs in that row. No such change still gives G.
    orbit = {permute(G, p) for p in permutations(range(N))}
    for i in range(N):
        changed = G[:i] + (G[i].translate(REVERSE),) + G[i + 1 :]
        assert changed not in orbit


def main():
    executable = sys.argv[1] if len(sys.argv) > 1 else "./one"
    matrices = list(sign_matrices())
    text = "".join(" ".join(g) + "\n" for g in matrices)
    result = subprocess.check_output([executable], input=text, text=True)
    check(matrices, result.splitlines())
    final = subprocess.check_output(
        [executable, "fixed"], input=" ".join(G) + "\n", text=True
    )
    assert final.splitlines()[-1].split() == ["end", "0", "4095", *G]
    sys.stdout.write(final)


if __name__ == "__main__":
    main()
