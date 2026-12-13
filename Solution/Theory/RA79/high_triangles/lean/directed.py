"""Generate Lean terms from the directed path and cycle certificates."""
import gzip
import json
import sys
from itertools import product

from late import Late, LABEL
from sampling import DIR, R, emit, header, red, turns


def path11_formula():
    """The first eleven vertices suffice for both twelve-vertex exclusions.

    Keep the overlap constraints of the path test and add all four red
    witness requests on each blue side, as in the eight-cycle test.
    """
    side = [2,-2]*5 + [2]
    returns, witnesses, facts = [], [], []
    for i in range(10):
        h,l = (i,i+1) if i%2 == 0 else (i+1,i)
        w = len(side)
        side.append(0)
        returns.append((h,l,w,1 if i == h else -1))
        facts.extend([(h,w,2),(l,w,-2)])
        witnesses.extend((x,w,s,t) for x,s,t in product((h,l),R,R))
    for i,j in product(range(11),repeat=2):
        if i%2 != j%2:
            facts.append((i,j,{1:1,-1:-1}.get(j-i,side[j])))
    data = dict(side=side,returns=returns,children=[],witnesses=witnesses,overlap=True,extra=0)
    formula,e = turns.sampling(**data)
    formula.extend([e(i,j,d)] for i,j,d in facts)
    return data, formula


def cycle8_formula():
    side = [2, -2] * 4
    returns, witnesses, facts = [], [], []
    for i in range(8):
        j = (i + 1) % 8
        h, l = (i, j) if side[i] == 2 else (j, i)
        m = len(side)
        side.append(0)
        returns.append((h, l, m, 1 if h == i else -1))
        facts.extend([(h, m, 2), (l, m, -2), (i, j, 1), (j, i, -1)])
        for x, a, b in product((h, l), R, R):
            witnesses.append((x, m, a, b))
    for i, j in product(range(0, 8, 2), range(1, 8, 2)):
        if abs(i - j) not in (1, 7):
            facts.extend([(i, j, -2), (j, i, 2)])
    data = dict(side=side, returns=returns, children=[], witnesses=witnesses, overlap=False, extra=0)
    formula, e = turns.sampling(**data)
    formula.extend([e(i, j, d)] for i, j, d in facts)
    return data, formula


def capture(kind):
    if kind == 'path11':
        data, formula = path11_formula()
        path = DIR / 'lean/directed_path11.json.gz'
    else:
        data, formula = cycle8_formula()
        path = DIR / 'parallel/cycles/certcycle8.json.gz'
    with gzip.open(path) as f:
        indices, hints = json.load(f)
    return data, [formula[i] for i in indices], hints


def build(kind):
    data, roots, hints = capture(kind)
    witnesses = data.pop('witnesses')
    a = Late(**data, witnesses=[])
    a.rows = range(len(a.side) + len(witnesses))
    size = dict(cycle8=8, path11=11)[kind]
    name = 'Directed' + kind.capitalize()
    cy = 'false' if kind == 'path11' else 'true'
    h = header.replace('Two successive one-way crossings', 'Directed crossing test, ' + kind)
    h = h.replace('lean/sampling.py','lean/directed.py').replace('RA79.ClauseRules','RA79.DirectedRules')
    h += f"""theorem DirectedPattern.{kind} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    (sep : JointSeparation M b) (k : Blue b) (r : Red d)
    {{p : Fin {size} → Ultrafilter X}} (pat : DirectedPattern M b d {size} {cy} p) : False := by
"""
    for i in range(size):
        t = LABEL[a.side[i]]
        a.steps += [f'let p{i} := p {i}', f'have h{i} : AtEnd M {t} p{i} := pat.ends {i}']
    for i,j in product(range(size), repeat=2):
        if i % 2 == j % 2:
            continue
        if i+1 == j or (cy=='true' and i+1==size and j==0):
            s = 1
        elif j+1 == i or (cy=='true' and j+1==size and i==0):
            s = -1
        else:
            s = a.side[j]
        a.steps += [f'have e{i}_{j} : first M p{i} p{j} = {LABEL[s]} := pat.labels {i} {j} (by decide)']
        a.add(f'unitEq e{i}_{j}',a.e(i,j,s))
    for i,j,w,s in a.returns:
        args = f'{red(s)} h{i} h{j} e{i}_{j}'
        a.steps += [f'obtain ⟨p{w},a{w},l{w},u{w}⟩ := DirectedPattern.edge sep k {args}']
        a.add(f'unitEq l{w}', a.e(i,w,2))
        a.add(f'unitEq u{w}', a.e(j,w,-2))
    a.make()
    for z,(i,w,s,t) in enumerate(witnesses,len(a.side)):
        if a.side[i] == 2:
            a.witness(z,i,w,s,t,f'a{w}.hw','k')
        else:
            a.witness(z,i,w,s,t,f'(a{w}.wl.revBlue k)','(br k)')
    out = h + ''.join('  '+s+'\n' for s in a.steps) + emit(roots,hints,a.proof)
    (DIR.parent / (name+'.lean')).write_text(out + '\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    for test in sys.argv[1:] or ('cycle8','path11'):
        build(test)
