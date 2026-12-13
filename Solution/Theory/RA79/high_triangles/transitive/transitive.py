"""Exclude a transitive tournament of signs on the six nonempty types."""
from itertools import combinations, permutations, product

I = range(3)
types = list(permutations(I, 2))
labels = range(1, 5)
reverse = [0, 2, 1, 4, 3]

def sign(i, j):
    return 1 if i < j else 2

def triangle(d, b, a):
    # Labels x to y, y to z, x to z.
    if d == 0:
        return a == b
    if b == 0:
        return d == a
    if a == 0:
        return d == reverse[b]
    if max(a, b, d) <= 2:
        return d == b != a
    if min(a, b, d) >= 3:
        return d != b or d == a
    return True

needs = {d: [(a,b) for a,b in product(labels, repeat=2) if triangle(d,b,a)]
         for d in (1, 3)}

def high(i, j, mixed):
    row = {t: (3,) for t in types}
    row[j,i] = (sign(i,j),)
    row[j,3-i-j] = (1,2) if mixed else (3-sign(i,j),)
    return row

H = {t: [high(*t, mixed) for mixed in (False, True)] for t in types}

def possible(p):
    if any(all(d not in p[t] for t in types) for d in (1,2)):
        return False
    for i,j in types:
        k = 3-i-j
        if p[i,j] == (3,):
            continue
        for s in p[i,j]:
            if s == 3:
                continue
            if s in p[j,i] or s in p[j,k]:
                return False
            if p[j,i] != (3,) and s != sign(i,j):
                return False
        for u,v in ((j,k),(k,j)):
            if 3 in p[i,u] and sign(i,u) != sign(u,v):
                return False
    return True

def edge(p, q, d):
    if d == 4:
        return edge(q, p, 3)
    if d < 3:
        return all((d not in p[t] or 3 in q[t]) and
                   (3-d not in q[t] or 3 in p[t]) for t in types)
    for t in types:
        if not ((3 in q[t] and 3 not in p[t]) or
                (q[t] == (3,) and p[t] != (3,))):
            continue
        i = t[0]
        if not any(all(b == i or s not in q[a,b] for a,b in types)
                   for s in (1,2)):
            return False
        if any(i not in u and sign(*u) in q[u] for u in types):
            return False
    return True

def indices(bits):
    while bits:
        yield (bits & -bits).bit_length()-1
        bits &= bits-1

def targets(P):
    return {t: sum(1<<i for i,p in enumerate(P) if p in H[t]) for t in types}

def prune(P, A, live, G):
    # A[i][d] stores possible neighbours in direction d as a bit set.
    changed = True
    while changed:
        changed = False
        for i in indices(live):
            for d in (1,3):
                for j in indices(A[i][d] & live):
                    if any(not (A[i][a] & A[j][b] & live) for a,b in needs[d]):
                        A[i][d] &= ~(1<<j)
                        A[j][reverse[d]] &= ~(1<<i)
                        changed = True
            if any(not (A[i][d] & live) for d in labels) or any(
                    not (A[i][d] & live & G[t]) for t in types for d in P[i][t]):
                live &= ~(1<<i)
                changed = True
    return live

def rooted(P, A, live, r):
    # Each entry is a profile together with the label from the chosen root.
    Y = [(r,0)] + [(i,d) for d in labels for i in indices(A[r][d] & live)]
    Q = [P[i] for i,_ in Y]
    B = [[0] + [sum(1<<b for b,(j,e) in enumerate(Y)
                    if A[i][c] & (1<<j) and triangle(d,c,e)) for c in labels]
         for i,d in Y]
    G = targets(Q)
    for t in types:
        G[t] &= sum(1<<i for i,(_,d) in enumerate(Y) if d in P[r][t])
    M = (1<<len(Y))-1
    while True:
        M = prune(Q, B, M, G)
        if not M & 1:
            return False
        remaining = M & (1 | B[0][1] | B[0][2] | B[0][3] | B[0][4])
        if remaining == M:
            break
        M = remaining
    for a,(i,d) in enumerate(Y):
        if not M & (1<<a):
            A[r][d] &= ~(1<<i)
            A[i][reverse[d]] &= ~(1<<r)
    return True

def main():
    subsets = [s for n in (1,2,3) for s in combinations((1,2,3),n)]
    P = []
    for x in product(subsets, repeat=6):
        p = dict(zip(types,x))
        if possible(p):
            P.append(p)
    A = [[0] + [sum(1<<j for j,q in enumerate(P) if edge(p,q,d))
                for d in labels] for p in P]
    G = targets(P)
    live = prune(P, A, (1<<len(P))-1, G)
    print(len(P), live.bit_count())
    for _ in range(4):
        for r in indices(live):
            if not rooted(P, A, live, r):
                live &= ~(1<<r)
        live = prune(P, A, live, G)
        print(live.bit_count())
        if not live:
            return
    raise RuntimeError("surviving profiles")

if __name__ == '__main__':
    main()
