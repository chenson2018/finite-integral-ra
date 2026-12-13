"""Local obstructions to requiring four high hitters, on at least five supports."""
from itertools import permutations

# Integers i denote the rows R_i. P(i) and N(i) are the actual high rows
# chosen from the two signed tails, containing D_i^+ and D_i^-.
def P(i): return i,1
def N(i): return i,2

def clauses(size, arrows, absent, obligations):
    symbols = {}
    def var(*key):
        return symbols.setdefault(key, len(symbols)+1)
    def hit(i,j): return var('hit',i,j)
    def arrow(i,j,d): return var('arrow',i,j,d)
    def tail(i,j,d): return var('tail',i,j,d)
    formula = []
    for i,j,d in arrows:
        formula.append((arrow(i,j,d),))
    for i,j in absent:
        formula.append((-hit(i,j),))

    def rules(indices):
        rows = indices+[f(i) for i in indices for f in (P,N)]
        for i in indices:
            yield (-hit(i,i),)
            for d in (1,2):
                yield (-hit((i,d),i),)
                yield (-tail(i,i,d),)
        for i,j in permutations(indices,2):
            yield (-hit(i,j),arrow(i,j,1),arrow(i,j,2))
            yield (-arrow(i,j,1),-arrow(i,j,2))
            yield (-hit(i,j),-hit(j,i))
            yield (hit(i,j),tail(i,j,1),tail(i,j,2))
            for d in (1,2):
                yield (-arrow(i,j,d),hit(i,j))
                yield (-arrow(i,j,d),tail(j,i,3-d))
                yield (-tail(i,j,d),-hit(i,j))
                yield (-tail(i,j,d),hit((i,d),j))
        for i,j,k in permutations(indices,3):
            for d in (1,2):
                no = -arrow(i,j,d)
                yield (no,-tail(i,k,d),hit(j,k))
                yield (no,-hit(i,k),-hit(j,k),arrow(i,k,3-d))
                yield (no,-hit(i,k),-hit(j,k),arrow(j,k,d))
                for u in rows:
                    yield (no,hit(i,k),hit(j,k),-hit(u,k),hit(u,i),hit(u,j),tail(j,k,d))

    roots = list(range(size))
    formula.extend(rules(roots))
    base = len(symbols)
    for k, triple in enumerate(obligations,size):
        # If the triple misses no root, it must miss another vertex k.
        # Copies for different triples may represent the same vertex.
        choices = [var('miss',k,t) for t in roots]
        extra = var('extra',k)
        formula.append((*choices,extra))
        for t in roots:
            for u in triple:
                formula.append((-choices[t],-hit(u,t)))
        for u in triple:
            formula.append((-extra,-hit(u,k)))
        for clause in rules(roots+[k]):
            if any(abs(a)>base for a in clause):
                formula.append((-extra,*clause))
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
        if not conflict(c):return False
        for x in c:occ.setdefault(-x,[]).append(c)
        if len(c)==1:units.append(c[0])
    return conflict([])

# Proof hints in clause-variable numbering. They are all checked below.
hints={'four-cycle': [[163, -143, 82, 117, 85, 93], [-143, 39, 42, 93, 65, 82, 85], [92, 96, 38, 59],
                [119, 143, 82, 93, 38, 59, 42], [-150, 143, 53, 153], [-92, 39, 150, -119, 93],
                [39, 85, 42, -47, 93, 153, 38, 82], [-119, 62, 42, 65, 82, 120],
                [119, 92, 81, 60, 38], [-252, 118], [-414, 81], [-544, -495, -119, 120, 567],
                [62, -119, -47, 65, 42], [120, -62, -119], [63, 143, 153, -62, 140],
                [-525, -41, 153, -150, -120, -62, 42, -495],
                [-41, -495, -150, 153, -120, -62, 42], [525, -495, 153, -150, -47, -120],
                [-150, -120, 153, -47, 42, 494],
                [-525, -92, -145, 105, -118, 42, -151, -94, -120, 85, -41],
                [-119, 414, 42, 153, 105], [544, 549, -495, -524, 119],
                [-62, -524, 119, -495, -507], [-544, 140, -495, 534, 119, -551, 568],
                [-84, -333], [-333, 42], [-551, 119, -495, 82, 42], [507, -495, 42, -47],
                [-495, 42, -47], [-82, 96, 495], [140, 92, 42, 65, 105, 119], [-576, 42, -47],
                [-140, 93, 82, 42, -47, 63, 153], [92, 82, 42, 105, 153],
                [-119, -92, 153, -47, 42], [93, 119, 118, 82, 38, 42, -92],
                [-162, 656, 153, -67, 82, 117, -93], [82, 153, 42, 105], [-814],
                [120, 154, -119, -47, 42], [42, -82, -119], [-576, -103], [-42, -119],
                [-120, 62, 92], [62, 92, -119], [92, -119], [-119], [140, 42, -62, -92],
                [-140, 59, -92, 141], [-62, -92], [59, 140, 494], [42, 47, 737],
                [-42, 575, 170], [47, -92], [-85, 737, 413], [-92], [123, 85, 495], [85, 42],
                [-85]],
 'mixed triangle': [[44, 79, 48], [-501], [-109, 79], [79], [70, 44, -280],
                    [-101, -98, 306, 304], [-307, -327, -338], [-505, 514, -88, -98, 86],
                    [210, 83, -92, 67, 233, 86], [83, 67, 44], [-225, 44, 67], [-204, 44, 48],
                    [-373, 63, -83], [-439, 64, -49, 50, 47], [-108], [44], [-338, -307, -83],
                    [-88], [67]],
 'monochromatic triangle': [],
 'path': [[-491, 52, -42, 59], [85, 96, -207, 166, 59, 52],
          [92, -134, 50, 39, 491, 82, -62, -42], [-85, -207, 133, -42, 39, -62],
          [-96, -42, -62], [92, 133, 50, -62, -42, 52], [-202, -42, 105, -171], [-571],
          [85, 59, -171, 90, 96, -42, 52], [-62, -92, -42], [-92, -42], [-333, -102],
          [-171, 207, -42], [-331, 59, -42, 96], [-170, -42], [59, -85, -103, -42, 96],
          [-54, -103, 332, 329], [-103, 96], [103, -42], [-42], [-96, 39, -45, 82],
          [-62, -49, 92, 52], [-49, 92], [85, 92, 52], [57, -97, -85, 52], [92, 52],
          [-85, 47, -92], [-159, 59, 39, -576, -45], [122, -49, 82, 47, 95], [52],
          [-122, -95, 62], [-576, -47, -64, -129], [82, -95, 39], [-65, -47, -95, -129],
          [-424, -414, -441, -47], [264, -252, 312, -280, -47], [85, 39], [39], [95],
          [-129, 62], [62]]}

def test(name,*args):
    f = clauses(*args)
    if not checked(f,hints[name]):
        raise RuntimeError(name)
    print(name,len(f),len(hints[name]))

if __name__ == '__main__':
    test('monochromatic triangle',3,[(0,1,1),(1,2,1),(2,0,1)],[],
         [(0,1,2),(0,N(0),N(2))])
    test('mixed triangle',4,[(0,1,1),(1,2,2),(2,0,1)],[(2,3)],
         [(0,1,2),(0,1,N(2)),(0,N(0),N(2)),(2,3,N(2)),
          (2,P(1),N(2)),(2,N(2),N(3)),(3,N(2),P(3))])
    test('four-cycle',5,[(0,1,1),(1,2,1),(2,3,1),(3,0,1)],[],
         [(0,1,2),(0,2,3),(0,N(0),N(3)),(1,2,3),(1,3,N(2)),
          (1,N(0),N(1)),(1,N(1),N(4)),(2,N(1),N(2)),(2,N(2),N(4))])
    test('path',5,[(0,1,1),(1,2,1),(2,3,1),(3,4,1)],[],
         [(0,1,2),(1,3,P(3)),(1,N(0),N(1)),(1,N(1),N(4)),
          (2,3,4),(3,N(2),N(3))])
