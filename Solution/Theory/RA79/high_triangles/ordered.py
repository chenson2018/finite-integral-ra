"""A joint red triangle implies either a compatible one or an ordered directed cycle."""
from itertools import combinations, permutations

def problem():
    variables = {}
    def var(*key):
        return variables.setdefault(key, len(variables)+1)
    def hit(i,j): return var('hit',i,j)
    def sign(i,j): return var('sign',i,j)
    formula = []
    add = formula.append
    X,Y,Z,A,B,C = range(6)
    anchors = (A,B,C)
    extra = [(i,d) for i in (Y,B,C) for d in (0,1)]
    V = list(range(6))+extra
    for i in V:
        add([-hit(i,i)])
        add([hit(a,i) for a in anchors])
    for i,j in ((A,B),(B,A),(A,C),(A,X),(B,Y),(C,Z)):
        add([hit(i,j)])

    def separate(i,j,condition):
        for k in V:
            add(condition+[-hit(k,i),-hit(k,j)])
            add(condition+[-hit(i,k),-hit(j,k)])
    for i,j in combinations((X,Y,Z),2):
        separate(i,j,[])
    for i,d in extra:
        separate(i,(i,d),[])
    for i,j in permutations(V,2):
        separate(i,j,[-hit(i,j)])
    for i,j,k in permutations(V,3):
        add([-hit(i,j),-hit(j,k),-hit(k,i)])

    for i in (Y,B,C):
        for j in V:
            if i==j:
                continue
            active = var('active',i,j)
            for k in anchors:
                add([-hit(k,j),hit(k,i),hit(i,j),active])
            r = var('role',i,j)
            for d in (0,1):
                cond = [-active,-r if d else r]
                add(cond+[hit((i,d),j)])
                for k in V:
                    add(cond+[-hit(i,k),-sign(i,k) if d else sign(i,k),hit(k,j)])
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

hints = [[37, 241], [44, 211], [-44, 226, 228, 245], [182, 62, 74, 139, -161, -162, -209, 196],
 [-77, -145, 146, 74, 139, -161, -162], [-51, -145, 146, 48, -161, -162],
 [-81, -145, 146, 78, 144, -161, -162], [-55, -159, -160, 146, -145], [-163, 111, 98],
 [-175, -55, 40, -151, 107], [-47, 166, -165, -49],
 [-27, -49, 139, -161, -165, 74, 40, -37], [-77, -145, 74, 139, -161, 162],
 [-175, -55, 40, 151, 118], [-49, -165, 74, 139, -161, 40, -37], [151, -55, -165, -159],
 [-55, -159, -165], [166, -47, -161, -77, 127, 139, -165], [-47, -77, -161, 139, 127, -165],
 [-77, 74, 139, -161, -165], [-98, -36, -32], [-111, -184, -32], [-98, -37],
 [-79, -161, -151, 109, -145, 146, -55, -162], [-161, -151, -55, -165, 107, 109, 146, 97],
 [-144], [-139], [-231], [-145, 40, -55, 112, 62], [40, 112, -55, 62], [-110, -55],
 [-177, 109, 120], [-81, 78, -145, 162], [-79, -55], [-55], [-51, 162], [-115, -111, -29],
 [-112], [-111]]

if __name__=='__main__':
    clauses=problem()
    if not checked(clauses,hints):
        raise RuntimeError("unverified proof")
    print(len(clauses),len(hints))
