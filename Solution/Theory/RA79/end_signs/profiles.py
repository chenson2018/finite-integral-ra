"""Check the three possible three-group diagrams. Standard library only."""
from itertools import combinations, product

I = range(6)
group = [i % 3 for i in I]
sign = [1, 1, 1, -1, -1, -1]
target = [(group[i] - sign[i]) % 3 for i in I]


def profiles(single):
    # A singleton group has two coordinates recording the very same cut.
    options = [[i] for i in I] + [[i,i+3] for i in range(3)]
    options += [[i,j] for i,j in combinations(I,2) if target[i] == target[j]]
    for t in options:
        if any((i in t) != (i+3 in t) for i in range(single)):
            continue
        cells = []
        for i in I:
            if i in t:
                cells.append([0])
                continue
            c = [-2,2]
            if any(target[j] == group[i] for j in t):
                # An arc missing i places its sample in this wall.
                # It forces the missing sign at this point.
                blocked = {sign[j] for j in t if target[j] != group[i]}
                c.extend(d for d in (-1,1) if d not in blocked)
            cells.append(c)
        for p in product(*cells):
            if all(p[i] == p[i+3] for i in range(single)):
                yield p


def blue(p,q):
    return all(a or abs(b) != 2 for a,b in zip(p,q))


def red(p,q):
    return all((a or b) and (abs(a) != abs(b) or a < 0 < b)
               for a,b in zip(p,q))


def mask(indices):
    return sum(1 << j for j in indices)


def each(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits -= b


def check(single):
    P = list(profiles(single))
    N = range(len(P))
    print('singleton groups', single, 'initial profiles', len(P))
    R = [mask(j for j in N if red(p,P[j])) for p in P]
    L = [mask(j for j in N if R[j] >> k & 1) for k in N]
    B = [mask(j for j in N if blue(p,P[j]) or blue(P[j],p)) for p in P]
    any_label = [R[k] | L[k] | B[k] for k in N]
    different = [mask(j for j,q in enumerate(P) if not q[i] and q[(i+3)%6])
                 for i in I if group[i] >= single]
    at = {(i,r): mask(j for j,q in enumerate(P) if abs(q[i]) == r)
          for i in I for r in range(3)}

    def local(j, available):
        # Every point in this test belongs to a recurring profile.
        m = available & any_label[j]
        if any(not (m & d) for d in different):
            return False
        for i,a in enumerate(P[j]):
            for r in range(3):
                if r == abs(a):
                    continue
                if a >= 0 and not (m & R[j] & at[i,r]):
                    return False
                if a <= 0 and not (m & L[j] & at[i,r]):
                    return False
        # Repeated x,y of profile j, with y -> u -> x.
        # For each of the two directions require a cyclic completer v,
        # and a second splitter r between the other clone and v.
        for u in each(m & R[j] & L[j]):
            if all(any(m & C[j] & D[v] & B[j]
                       for v in each(m & C[j] & D[u] & B[j]))
                   for C,D in [(R,L),(L,R)]):
                return True
        return False

    def close(m):
        while True:
            keep = mask(j for j in each(m) if local(j,m))
            if keep == m:
                return m
            print('remaining', keep.bit_count())
            m = keep

    M = close(mask(N))
    if not M:
        return
    assert single == 2

    # A low sample q can be below an old point p, or red to it.
    low = [mask(k for k in each(M) if blue(P[k],p)) | R[j] | L[j]
           for j,p in enumerate(P)]
    old = [mask(k for k in each(M) if low[k] >> j & 1) for j in N]
    direction = {1:R, -1:L}
    need = {j: [direction[d][j] & mask(k for k in each(M)
                if all(a != d or abs(b) == 2 for a,b in zip(P[j],P[k])))
                for d in (-1,1)] for j in each(M)}

    def prune(m,lo):
        while True:
            keep = mask(j for j in each(m)
                        if all(m & lo & candidates for candidates in need[j])
                        and local(j,m))
            if keep == m:
                return m
            m = keep

    # A profile of the selected high probe indexed by i.
    def generic(i,p):
        return (not p[target[i]] and not p[target[i]+3] and
                all(abs(p[k]) != 2 for k in I if k != i
                    and (group[i] != group[k] or group[i] >= single)))

    def crosses(G):
        # The two independent sampling orders give a blue and a red edge.
        for i,j in product(I,repeat=2):
            if target[i] == group[j] or target[j] != group[i]:
                continue
            for c,d in product((-1,1),repeat=2):
                if (c,d) != (sign[i], -sign[i]):
                    yield direction[c][G[i]] & direction[d][G[j]]

    branches = 0

    def search(m,lo,required,low_required,demands):
        nonlocal branches
        branches += 1
        m = prune(m,lo)
        if m & required != required:
            return False
        missing = [m & a for a in demands if not a & required]
        if missing:
            for k in each(min(missing,key=int.bit_count)):
                if search(m & any_label[k],lo & low[k],required | (1<<k),
                          low_required,demands):
                    return True
            return False
        pending = [m & lo & a for j in each(required) for a in need[j]
                   if not a & low_required]
        if not pending:
            return True
        for k in each(min(pending,key=int.bit_count)):
            if search(m & old[k],lo & low[k],required | (1<<k),
                      low_required | (1<<k),demands):
                return True
        return False

    count = 0
    choices = [[j for j in each(M) if generic(i,P[j])] for i in I]
    for G in product(*choices):
        count += 1
        m = lo = M
        for i,q in enumerate(G):
            lo &= low[q]
            m = mask(j for j in each(m) if
                     (blue(P[j],P[q]) if P[j][i] else
                      (direction[sign[i]][j] >> q & 1)))
        if search(m,lo,mask(set(G)),0,list(crosses(G))):
            raise AssertionError(G)
    print('generic choices',count,'branches',branches,'survivors',0)


if __name__ == '__main__':
    for single in range(3):
        check(single)
