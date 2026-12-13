"""A crossing toward an unpaired probe and a three-colour obstruction."""
import gzip
import json

from turns import HERE, R, bad, replay, sampling


def problem(case):
    # High H, its negative conditional companion N, other low probes.
    side = [2, -2, -2]
    if case == 1:
        side.extend([-2, 0])
        returns = [(0, 1, 4, -1)]
        witnesses = [(0, 4, -1, 1), (4, 1, -1, -1)]
        choices = [(0, 1), (1, 1), (1, -1), (2, 1), (2, -1), (3, 1), (3, -1),
                   (7, 1), (9, -1), (11, -1), (15, -1)]
    else:
        side.extend([0, 0])
        returns = [(0, 2, 3, 1), (0, 1, 4, -1)]
        witnesses = [(0, 3, 1, 1), (0, 3, -1, 1), (0, 3, -1, -1),
                     (3, 2, -1, -1), (4, 1, 1, -1), (4, 1, -1, -1),
                     (9, 10, -1, -1)]
        if case == 2:
            witnesses.append((3, 2, 1, -1))
        choices = [(0, 1), (1, 1), (1, -1), (2, 1), (2, -1),
                   (9, 1), (9, -1), (11, 1), (11, -1), (13, 1)]
    children = [(0, 1, -1)]
    for i, d in choices:
        j = len(side)
        side.extend([-side[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j+1, d) if side[i] == 2 else (j, i, j+1, -d))
    f, e = sampling(side, returns, children, witnesses, overlap=case == 1)

    def add(*clause):
        f.append(list(clause))

    high = [i for i, b in enumerate(side) if b == 2]
    low = [i for i, b in enumerate(side) if b == -2]
    if case == 1:
        add(e(0, 1, 1))
        for l in low:
            add(e(0, l, -2), e(l, 0, 2))
        for i in (2, 3):
            add(-e(i, 1, 1))
            add(-e(i, 4, 1))
        # The joint positive comparison from 2 to 3.
        for a, b, c in bad:
            if a == 1:
                for i in range(len(side)):
                    add(-e(3, i, b), -e(2, i, c))
            if b == 1:
                for i in range(len(side) + len(witnesses)):
                    add(-e(i, 2, a), -e(i, 3, c))
    else:
        add(e(0, 2, 1))
        add(e(0, 1, -2))
        for h in high:
            add(e(h, 2, -2), e(2, h, 2))
            add(-e(2, h, -1))
        for l in low:
            if case == 0:
                add(e(l, 0, 2))
            else:
                for h in high:
                    for d in R:
                        add(-e(h, l, d), -e(l, h, -d))
    return f


if __name__ == "__main__":
    with gzip.open(HERE / "incoming.json.gz", "rt") as handle:
        proofs = json.load(handle)
    for case in range(3):
        clauses = problem(case)
        proof = proofs[case]
        if not replay(clauses, proof):
            raise ValueError("Invalid certificate")
        print(case, len(clauses), len(proof))
