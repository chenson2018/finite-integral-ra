"""A crossing toward an unpaired probe and a three-colour obstruction."""

from turns import sampling


def problem(case):
    # High H, its negative conditional companion N, other low probes.
    side = [2, -2, -2]
    side.extend([0, 0])
    returns = [(0, 2, 3, 1), (0, 1, 4, -1)]
    witnesses = [(0, 3, 1, 1), (0, 3, -1, 1), (0, 3, -1, -1),
                 (3, 2, -1, -1), (4, 1, 1, -1), (4, 1, -1, -1),
                 (9, 10, -1, -1)]
    choices = [(0, 1), (1, 1), (1, -1), (2, 1), (2, -1),
               (9, 1), (9, -1), (11, 1), (11, -1), (13, 1)]
    children = [(0, 1, -1)]
    for i, d in choices:
        j = len(side)
        side.extend([-side[i], 0])
        children.append((i, j, d))
        returns.append((i, j, j+1, d) if side[i] == 2 else (j, i, j+1, -d))
    f, e = sampling(side, returns, children, witnesses)

    def add(*clause):
        f.append(list(clause))

    high = [i for i, b in enumerate(side) if b == 2]
    low = [i for i, b in enumerate(side) if b == -2]
    add(e(0, 2, 1))
    add(e(0, 1, -2))
    for h in high:
        add(e(h, 2, -2), e(2, h, 2))
        add(-e(2, h, -1))
    for l in low:
        add(e(l, 0, 2))
    return f
