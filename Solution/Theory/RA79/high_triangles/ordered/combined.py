"""Under no simultaneous triangle, every ordered cycle of length three hits all high probes."""
from itertools import permutations

def problem(k=None,sign=1):
    variables = {}
    def var(*key):
        return variables.setdefault(key,len(variables)+1)
    def hit(i,j):return var('hit',i,j)
    def edge(i,j,d):return var('edge',i,j,d)
    def tail(i,j,d):return var('tail',i,j,d)
    formula = []
    add = formula.append
    signs = (1,2)
    if k is None:
        roots = list(range(7))
        extra = [(1,2),(2,1),(6,1),(6,2)]
        hitters = (3,4,5)
        for i in range(3):
            add([hit(i+3,i)])
            add([-hit(i,6)])
        add([hit(3,6)])
        add([edge(1,2,1)])
    else:
        roots = list(range(5))
        extra = [(i,d) for i in (1,3,4) for d in signs]
        hitters = (0,1,2)
        add([hit(2,3)])
        add([hit(k-1,4)])
        add([sign*hit(3,k)])
        add([-sign*hit(3,4)])
    V = roots + extra
    for i in range(3):
        add([hit(i,(i+1)%3)])
    for i in V:
        add([-hit(i,i)])
        add([hit(a,i) for a in hitters])
        for j in V:
            add([-hit(i,j),edge(i,j,1),edge(i,j,2)])
            add([-edge(i,j,1),-edge(i,j,2)])
            for k in V:
                add([hit(i,j),hit(k,i),-hit(k,j),tail(i,j,1),tail(i,j,2)])
            for d in signs:
                add([-edge(i,j,d),hit(i,j)])
                for k in V:
                    add([-tail(i,j,d),-edge(i,k,d),hit(k,j)])
                if (i,d) in extra:
                    add([-tail(i,j,d),hit((i,d),j)])

    def separate(i,j,condition):
        for k in V:
            add(condition+[-hit(k,i),-hit(k,j)])
            add(condition+[-hit(i,k),-hit(j,k)])
    for i,d in extra:
        separate(i,(i,d),[])
    for i,j in permutations(V,2):
        separate(i,j,[-hit(i,j)])

    for i,j in permutations(V,2):
        for k in V:
            role = var('role',i,j,k)
            for a in V:
                add([role,hit(i,k),hit(j,k),hit(a,i),hit(a,j),-hit(a,k)])
            for d in signs:
                add([-role,-edge(i,j,d),tail(i,k,3-d)])
                add([-role,-edge(i,j,d),tail(j,k,d)])
    return formula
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
    (None, 1): [[-24, 1795, 1801, 1807], [24, 1801, 1811, 1807, 1805], [1801, 1803, 1806, 1807, 1811, 1805], [-24, 1807], [1807, 1811], [-388, 1811], [1811], [-65]],
    (1, -1): [[156, 64, 1752, 1741], [-52, 1741, 1783, 1752, 1794], [52, 1762, 1773], [157, 21, 1794, 1783], [-57, 64, 1774, 1763], [-18, 57], [-50, 76, 1786, 57, -52], [-52, 1763, 1774, 1786, 1794, 1783], [57, 323, -70, 324, 58], [-50, -168], [-168], [-49]],
    (1, 1): [[-52, 1741, 21, 1794, 1783, 1750, 1753], [-158], [-70, 325], [61, 70], [70]],
    (2, -1): [[157, 323, 76, 1753, 21, 1794, 1783, 1750], [-64, 1750, 1762, 1753, 1794, 1783, 1773], [-157, 322, 1787, 1751, 300], [76, 157, 1797, 1786], [87, 1787, 1798], [157, 76, 1794, 1797], [-61, 339, 301, 153, 53, 1806], [-87, 1794, 1806, 1797], [87, 1798, 1809], [-61, 339, 76], [-87], [280]],
    (2, 1): [[-140, -153, 1807, 1796, 1785, 1750, 1752, 339], [-153, 152, 1803, 1792, 1807, 1796, 1785, 1750, 1752], [-87, 1750, 1762, 1803, 1792, 1807, 1796, 1785, 1773, 1752], [153, 1752, 1762, 1773], [64, 1785, 1796], [279]],
}

if __name__ == '__main__':
    for case,proof in hints.items():
        formula = problem(*case)
        if not checked(formula,proof):
            raise RuntimeError('unverified proof')
        print(case,len(formula),len(proof))
