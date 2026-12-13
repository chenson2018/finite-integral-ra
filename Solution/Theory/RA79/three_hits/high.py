"""Ordered high probes and ordinary profiles for the four-support case."""
from itertools import combinations, permutations, product

I = range(4)
R = (1, 2)
D = (1, 2, 3)
G = tuple(tuple(1 if j == (i+1)%4 else 3 for j in I) for i in I)

def wall(row, M):
    # The row can be an ordinary point. For each high support it hits,
    # check forced return signs on the upper probes missing the support.
    V = range(len(M))
    for j in V:
        if row[j] == 3:
            continue
        U = [u for u in V if row[u] == M[u][j] == 3]
        for u in U:
            forbidden = {M[u][v] for v in V if M[v][j] == 3}
            forbidden.update(3-M[v][u] for v in U)
            if 1 in forbidden and 2 in forbidden:
                return False
    return True

def valid(row, M):
    for i, j in permutations(range(len(M)), 2):
        a, b, c = row[i], M[i][j], row[j]
        if max(a,b,c) < 3 and not a == b != c:
            return False
    return wall(row, M)

def ordered(M):
    return all(valid(row, M) for row in M)

def project(t, kind):
    # A probe whose row hits H_(t+1) only, and its column on G.
    a, b, d = ((2,1,1), (3,1,1), (2,1,2), (2,3,1), (2,3,2), (3,1,2))[kind]
    row = tuple(d if i == (t+1)%4 else 3 for i in I)
    col = tuple(a if i == (t-2)%4 else b if i == (t-1)%4 else 3 for i in I)
    return row, col

def append(M, row, col):
    return tuple(r+(c,) for r,c in zip(M,col)) + (row+(3,),)

def extend(X, Y):
    a, b = X
    c, d = Y
    S = append(G,a,b)
    for u, v in product(D, repeat=2):
        M = append(S,c+(v,),d+(u,))
        if ordered(M):
            yield (u,v), M

def check_high():
    for t in I:
        assert {k for k in range(6) if ordered(append(G,*project(t,k)))} == {0,1,2}
        # Kind 2 is incompatible with any double-hit probe at opposite t.
        for k in (0,2):
            assert not list(extend(project(t,2), project((t+2)%4,k)))
    for i,j,k,l in product(I,I,(0,1),(0,1)):
        X = project(i,k)
        Y = project(j,l)
        actual = {p for p,M in extend(X,Y)}
        expected = {(Y[1][i], X[1][j])}
        if actual != expected:
            # Add a guaranteed double-hit probe opposite the double-hit member.
            A,B = project(((i if not k else j)+2)%4,0)
            actual = {p for p,M in extend(X,Y) for a,b,c,d in product(D,repeat=4)
                      if ordered(append(M,A+(a,b),B+(c,d)))}
        assert actual == expected

# Slots 0..3 are G_i. Slots 4..7 are the double-hit probes of row types 0..3.
V = range(8)
M = tuple(tuple(project(j%4,int(j<4))[1][i%4] for j in V) for i in V)
assert ordered(M)

def signature(x):
    # All possible ordered pairs of row types at a positive and a negative
    # high neighbour of x. Include both chosen witnesses in the wall test.
    return {(u%4,v%4) for u,v in product(V,repeat=2)
            if valid(x+(1,2), enlarged[u,v])}

enlarged = {(u,v): tuple(tuple(M[i][j] for j in (*V,u,v)) for i in (*V,u,v))
            for u,v in product(V,repeat=2)}

def enumerate_points():
    check_high()
    for i in I:
        assert signature(M[i]) == {((i+1)%4,(i+2)%4)}
    for x in product(D,repeat=8):
        if not valid(x,M):
            continue
        S = signature(x)
        assert all(b in (a,(a+1)%4) for a,b in S)
        for a,b in product(range(1,16),repeat=2):
            if not all((i,j) in S for i,j in product(I,I) if a>>i&1 and b>>j&1):
                continue
            if all(c == 3 or (a if c==1 else b)>>(k%4)&1 for k,c in enumerate(x)):
                yield (*x,a,b)

if __name__ == '__main__':
    points = list(enumerate_points())
    assert len(points) == 88
    print(len(points))
    for x in points:
        print(*x)
