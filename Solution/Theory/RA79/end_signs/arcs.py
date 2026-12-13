"""Enumerate the possible signed support incidence diagrams. Needs python-sat."""
from itertools import permutations, product
from pysat.solvers import Solver
from pysat.formula import IDPool


def classify(n, p, edges):
    # A group is a set of classes occurring as the target of some arc.
    groups = {target for _, target, _ in edges}
    assert set().union(*groups) == set(range(n))
    assert sum(map(len, groups)) == n
    if len(groups) == 2:
        assert n == p == 4
        for i in range(n):
            assert len([e for e in edges if e[0] == i]) == 1
        return 'two pairs'
    assert len(groups) == 3
    # In this order the positive arcs go to group (j-1) mod 3.
    for order in permutations(groups):
        if [len(t) for t in order] != sorted(map(len, order)):
            continue
        if sorted((a, order.index(t), d) for k, t, d in edges
                  for a in [next(i for i, g in enumerate(order) if k in g)]) == sorted(
                (a, (a-d) % 3, d) for a in range(3) for d in (-1, 1)):
            return 'three groups'
    raise AssertionError(edges)


def diagrams(n, p, m):
    vertices = set(range(n))
    isolated = set(range(p, n))
    plus, minus = set(range(m)), set(range(m, p))
    targets = ([frozenset([i]) for i in isolated] +
               [frozenset(t) for t in product(plus, minus)])
    arcs = [(k,t) for k in vertices for t in targets if k not in t]
    var = IDPool().id
    active = {u: var(('arc', u)) for u in arcs}
    wall = {(u,i): var(('wall',u,i)) for u in arcs
            for i in vertices - u[1] - {u[0]}}
    # An isolated class may have representatives of either eventual sign.
    sign = {u: var(('sign', u if u[0] in isolated else u[0])) for u in arcs}
    with Solver(name='cadical195') as solver:
        add = solver.add_clause
        for u in arcs:
            if u[0] not in isolated:
                add([sign[u] if u[0] in plus else -sign[u]])
        for k in vertices:
            add([active[u] for u in arcs if u[0] == k])
            add([active[u] for u in arcs if k in u[1]])
        for u, v in product(arcs, repeat=2):
            k,t = u
            j,q = v
            if j not in t:
                continue
            cond = [-active[u], -active[v]]
            if q & t:
                add(cond)
                continue
            for i in vertices - t - q - {k}:
                # Signs missing at the two samples in this common wall.
                for d in (-1,1):
                    add(cond + [-d*sign[v], -d*wall[u,i]])
                    add(cond + [-d*sign[v],  d*wall[v,i]])
        for u in arcs:
            k,t = u
            rest = vertices - t - {k}
            for d, i in product((-1,1), rest):
                choices = []
                for v in arcs:
                    j,q = v
                    if j not in t or i not in q:
                        continue
                    b = var(('choice', u,d,v))
                    choices.append(b)
                    add([-b, active[v]])
                    for z in rest - q:
                        add([-b, -d*wall[u,z]])
                add([-active[u], -d*wall[u,i]] + choices)
        while solver.solve():
            model = set(solver.get_model())
            chosen = [u for u in arcs if active[u] in model]
            yield [(k,t,1 if sign[k,t] in model else -1) for k,t in chosen]
            # Block just this signed diagram, ignoring auxiliary choices.
            keys = list(active.values()) + [sign[u] for u in chosen]
            add([-a if a in model else a for a in keys])


if __name__ == '__main__':
    for n in range(4, 8):
        for p in range(n+1):
            for m in ([0] if p == 0 else range(1, p//2+1)):
                kinds = [classify(n,p,e) for e in diagrams(n,p,m)]
                print(n, p, m, len(kinds), *sorted(set(kinds)))
