"""Three finite tests for absence of ordered red contacts between opposite ends."""
from itertools import combinations, product

A = (1, -1, 2, -2)
R = (1, -1)

def legal(a, b, c):
    if abs(a) == abs(b) == abs(c) == 1:
        return a == b == -c
    if abs(a) == abs(b) == abs(c) == 2:
        return a != b or a == c
    return True

bad = [v for v in product(A, repeat=3) if not legal(*v)]

def problem(mode):
    # High roots 0, 1 and their signed low companions with middle columns.
    H = [0, 1]
    L = [2, 4, 6, 8]
    returns = [(0, 2, 3, 1), (0, 4, 5, -1), (1, 6, 7, 1), (1, 8, 9, -1)]
    children = [(i, j, d, -2) for i, j, w, d in returns]
    if mode != 'twins':
        # High companions of low 2, sign measured from 2.
        H += [10, 12]
        returns += [(10, 2, 11, -1), (12, 2, 13, 1)]
        children += [(2, 10, 1, 2), (2, 12, -1, 2)]
    if mode == 'cross':
        L += [14]
        returns += [(0, 14, 15, 1)]
    V = range(returns[-1][2]+1)
    f = []
    def add(*c): f.append(list(c))
    def e(i, j, d): return 1 + 4 * (i * len(V) + j) + A.index(d)
    for i, j in product(V, repeat=2):
        row = [e(i, j, d) for d in A]
        add(*row)
        for a, b in combinations(row, 2):
            add(-a, -b)
        if j in H:
            add(-e(i, j, -2))
        if j in L:
            add(-e(i, j, 2))
        if i == j:
            for d in R:
                add(-e(i, j, d))
    for i, j, k in product(V, repeat=3):
        for a, b, c in bad:
            add(-e(i, j, a), -e(j, k, b), -e(i, k, c))
    for h, l, w, d in returns:
        for i, j, r in ((h, l, d), (h, w, 2), (w, l, 2)):
            for k in V:
                for a, b, c in bad:
                    if a == r:
                        add(-e(j, k, b), -e(i, k, c))
                    if b == r:
                        add(-e(k, i, a), -e(k, j, c))
        for i in V:
            for r in R:
                for k in H:
                    add(-e(i, w, r), -e(i, k, r), e(k, w, -2))
                for k in L:
                    add(-e(i, w, r), -e(i, k, r), e(k, w, 2))
        for i, k, r, side in children:
            add(-e(i, w, r), e(k, w, -side))

    for i, j in product(H, L):
        add(e(i, j, -2))
        if mode != 'twins':
            add(e(j, i, 2))
    if mode == 'twins':
        add(e(0, 1, 2))
        add(e(1, 0, 2))
        add(e(1, 3, 1))
        return f

    for side, blue in ((H, 2), (L, -2)):
        for i, j in product(side, repeat=2):
            for d in R:
                add(-e(i, j, d), e(j, i, -d))
                for k in side:
                    add(-e(i, j, d), -e(i, k, d), e(j, k, blue))
                    add(-e(i, j, d), -e(i, k, blue), e(k, j, d))
                    add(-e(i, j, d), -e(i, k, -d), e(j, k, d))
    add(e(0, 1, 1))
    for i, j, b in ((2, 4, -2), (6, 8, -2), (10, 12, 2)):
        add(e(i, j, 1), e(i, j, b))
    if mode == 'align':
        add(-e(2, 4, 1), -e(2, 6, 1), -e(2, 8, -1), -e(0, 10, -1), -e(0, 12, 2))
    if mode == 'cross':
        add(-e(2, 14, -2))
    return f
def checked(formula, hints):
    """Check each small lemma by deriving a conflict assuming its negation."""
    occ={}
    units=[]
    def conflict(c):
        truth=set()
        todo=units+[-x for x in c]
        while todo:
            x=todo.pop()
            if -x in truth:return True
            if x in truth:continue
            truth.add(x)
            for clause in occ.get(x,()):
                if not truth.isdisjoint(clause):continue
                left=[v for v in clause if -v not in truth]
                if not left:return True
                if len(left)==1:todo.append(left[0])
        return False
    for c in formula:
        for x in c:occ.setdefault(-x,[]).append(c)
        if len(c)==1:units.append(c[0])
    for c in hints:
        assert c
        if not conflict(c):return False
        for x in c:occ.setdefault(-x,[]).append(c)
        if len(c)==1:units.append(c[0])
    return conflict([])

hints = {
    'twins': [[-386, -389, -393], [-294], [-389, -29], [-385, -393], [-369, -386, 120, 118, 108, -393], [-393, 118, 372, 120, 108, 388], [-386, -394], [-38, -29], [-29], [-385], [-370, -394], [-369, -318], [-113, -273, 108], [-273, 108, -334, 116], [-114, 108, -274], [108, -334, 116], [-213], [-113, -109], [111, 114], [119, 108], [114], [108, -153], [-229, 111], [-152, 125, -231], [-153]],
    'align': [[-749, 319, -765], [-318], [-309], [-765, 655, 150], [-654, 768, -146, -38, -137], [99, -137, -146], [-50], [-137], [260]],
    'cross': [[-61]],
}

if __name__ == '__main__':
    for mode in ('twins', 'align', 'cross'):
        f = problem(mode)
        if not checked(f, hints[mode]):
            raise ValueError('invalid proof')
        print(mode, len(f), len(hints[mode]))
