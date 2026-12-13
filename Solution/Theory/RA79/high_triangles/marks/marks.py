"""A mixed return sees its whole input colour below it. Cyclic signs only."""
from collections import deque
from functools import cache
from itertools import product

TYPES = [(0,1), (1,0), (1,2), (2,1), (2,0), (0,2)]
LABELS = (1,2,3,4)
RED = (1,2)

def sign(t):
    i,j = t
    return 1 if (j-i)%3 == 1 else 2

def triangle(a,b,c):
    if max(a,b,c) <= 2:
        return a == b != c
    if min(a,b,c) >= 3:
        return a != b or a == c
    return True

def ordered(x,y):
    if x[1] != y[0]:
        return (3,)
    if x[0] == y[1]:
        return (sign(x),)
    return RED

def mark(x,y):
    if x[1] == y[0]:
        return (4,)
    if x[0] != y[0]:
        return (3-sign(x),)
    return (3,sign(x))

def pair_before(d):
    return lambda c,b: triangle(d,b,c)

def pair_after(d):
    return lambda a,c: triangle(a,d,c)

def imply_mark(d,blue):
    return lambda a,c: a != d or c == blue

def high(a,b,c):
    return a > 2 or a != b or c == 4

def low(a,b,c):
    return a > 2 or a != b or c == 3

def problem(same,canonical):
    # H is index 0 and X index 1. A second copy of a type is allowed.
    primary = [TYPES[0], TYPES[0] if same else TYPES[5]]
    primary += [t for t in TYPES if t not in primary]
    n = len(primary)
    # Each ordinary return starts at a high probe and then takes a low
    # neighbour. Two more start at the first low and take a high neighbour.
    returns = [(0,1 if canonical else 2)]
    returns += [(1,sign(primary[1])),(3,2),(5,2)]
    if canonical:
        returns += [(6,1),(6,2)] if same else [(2,2),(4,2)]
    N = n + 2*len(returns) + 4
    H = list(range(n)) + [N-4,N-2]
    L = list(range(n,N-4,2))
    triples = [(h,l,l+1,d) for l,(h,d) in zip(L,returns)]
    triples += [(N-4,n,N-3,2),(N-2,n,N-1,1)]
    V = range(N)
    domains = {}
    rules = []
    def allow(i,j,labels):
        domains[i,j] &= frozenset(labels)
    def rule(f,*cells):
        rules.append((cells,f))
    for i,j in product(V,repeat=2):
        domains[i,j] = frozenset(LABELS)
        if i == j: allow(i,j,(3,4))
        if j in H: allow(i,j,(1,2,3))
        if j in L: allow(i,j,(1,2,4))
    for i in H:
        domains[i] = frozenset([primary[i]] if i<n else TYPES)
    for i,j in product(H,repeat=2):
        rule(lambda x,y,a: a in ordered(x,y),i,j,(i,j))
    for i,j,k in product(V,repeat=3):
        rule(triangle,(i,j),(j,k),(i,k))
    for h,l,w,d in triples:
        for x in H:
            rule(lambda a,b,c: c in mark(a,b),x,h,(x,w))
            if not canonical and h<n and x<n and d==sign(primary[h]):
                if primary[x][0] == primary[h][0]:
                    allow(x,w,(3,))  # earlier canonical result
        for i,j,r in ((h,l,d),(h,w,3),(w,l,3)):
            for k in V:
                rule(pair_before(r),(i,k),(j,k))
                rule(pair_after(r),(k,i),(k,j))
        for i in V:
            for k in H: rule(high,(i,w),(i,k),(k,w))
            for k in L: rule(low,(i,w),(i,k),(k,w))
        for a,b,_,s in triples:
            if a<n:
                rule(imply_mark(s,3),(a,w),(b,w))
            else:
                rule(imply_mark(3-s,4),(b,w),(a,w))
    allow(1,n+1,(sign(primary[1]),))
    return domains,rules

@cache
def project(f,sets):
    return tuple(map(frozenset,zip(*(r for r in product(*sets) if f(*r)))))

def exclude(same,canonical):
    domains,rules = problem(same,canonical)
    lookup = {c:[] for c in domains}
    for r in rules:
        for c in r[0]: lookup[c].append(r)
    nodes = 0
    activity = dict.fromkeys(domains,0)
    def solve(D,changed):
        nonlocal nodes
        nodes += 1
        todo = deque(changed)
        while todo:
            for cells,f in lookup[todo.popleft()]:
                values = project(f,tuple(D[c] for c in cells))
                if not values:
                    for c in cells: activity[c] += 1
                    return False
                for c,v in zip(cells,values):
                    if not D[c] <= v:
                        D[c] &= v
                        if not D[c]: return False
                        todo.append(c)
        left = [c for c in D if len(D[c])>1]
        if not left: return True
        c = min(left,key=lambda c:(len(D[c]),-activity[c],-len(lookup[c])))
        for a in D[c]:
            if solve({**D,c:frozenset([a])},[c]): return True
        return False
    if solve(domains,domains):
        raise RuntimeError('surviving table')
    print('same type',same,'canonical',canonical,'nodes',nodes,flush=True)

if __name__ == '__main__':
    for canonical in (True,False):
        for same in (False,True):
            exclude(same,canonical)
