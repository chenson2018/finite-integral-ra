"""Reconstruct the four ordinary-point tests of rectangle/nohex.md."""
import gzip
import json
import sys

from sampling import DIR, R, blue, emit, header, red
from path_proofs import Graph
import nohex


def inputs(stage):
    with gzip.open(DIR / 'rectangle/nohex.json.gz') as f:
        indices, hints = json.load(f)[stage]
    wanted = set(indices)
    roots = []
    count = 0
    data = {}
    original = nohex.sampling

    def record(side, returns, children, witnesses, **kwargs):
        data.update(side=side, returns=returns, children=children, witnesses=witnesses,
                    overlap=False, extra=kwargs['extra'])
        return original(side, returns, children, witnesses, **kwargs)

    def save(*lits):
        nonlocal count
        if count in wanted:
            roots.append(lits)
        count += 1

    nohex.sampling = record
    try:
        nohex.problem(stage,save)
    finally:
        nohex.sampling = original
    assert len(roots) == len(indices)
    witnesses = data.pop('witnesses')
    data['extra'] += len(witnesses)
    a = Graph(**data,witnesses=[])
    a.wanted = set(roots)
    return a, witnesses, roots, hints


def ring(a):
    """Install the six original probe rows and their six separators."""
    for i in range(3):
        a.steps.extend([f'let p{i} := H {i}',f'let p{i+3} := L {i}',
                        f'have h{i} := c.high {i}',f'have h{i+3} := c.low {i}'])
    for i in range(3):
        j = 3 + (i+1)%3
        a.steps.append(f'have n{i}{j} : ¬ JointRed M p{i} p{j} := fun a ↦ (c.edges {i} {j-3}).mp a rfl')
        a.add(f'unitEq (PathTests.missing h{j} n{i}{j})',a.e(i,j,-2))
    for index,(i,j,w,_) in enumerate(a.returns[:6]):
        m, n = ('back','forward') if i != j-3 else ('hl','lh')
        t = 1 if i == j-3 else -1
        a.add(f'unitEq (sg.{m} {j-3})',a.e(i,j,t))
        a.add(f'unitEq (sg.{n} {j-3})',a.e(j,i,-t))
        edge = f'c.diagonal {i}' if t == 1 else f'c.step {j-3}'
        a.steps.extend([f'obtain ⟨p{w},s{w}⟩ := ({edge}).separation k h{i} h{j}',
                        f'have a{w} := s{w}.arch k'])
        a.add(f'unitEq s{w}.left',a.e(i,w,2))
        a.add(f'unitEq s{w}.right',a.e(j,w,-2))


def fixed(a,x,i,d):
    """x is an ordinary row. i is its actual target, i+1 the actual middle."""
    b = -a.side[i]
    w = i+1
    a.steps.append(f'obtain ⟨p{i},p{w},_,_,t{i}⟩ := Hexagon.target M x{x} {blue(b)} {red(d)}')
    if b == 2:
        a.steps.extend([f'have h{i} := t{i}.target',f'have w{w} := t{i}.window k'])
    else:
        a.steps.extend([f'have h{i} := t{i}.backTarget k',f'have w{w} := t{i}.backWindow k'])
    a.steps.append(f'have f{w} := t{i}.free')
    a.add(f'unitEq t{i}.sign', a.e(x,i,d))
    a.add(f'unitEq t{i}.mark', a.e(x,w,b))
    a.joint(w,i,b,f't{i}.side')
    a.marks(w)


def graph(a, witnesses):
    a.make()
    for z,(i,w,u,v) in enumerate(witnesses,len(a.side)):
        joint = f'a{w}.hw' if a.side[i] == 2 else f'(a{w}.wl.revBlue k)'
        a.witness(z,i,w,u,v,joint,blue(a.side[i]))
    for i,s in enumerate(a.side):
        if s != 2:
            continue
        for j,t in enumerate(a.side):
            if t == -2:
                a.add(f'HiddenRules.implies (missReverse k h{i} h{j})', -a.e(i,j,-2),a.e(j,i,2))
                a.add(f'HiddenRules.implies (missReverseBack k h{i} h{j})', -a.e(j,i,2),a.e(i,j,-2))
    for i,j,d in a.children:
        a.steps.append(f'have hit{j} := c{j}.hitAtEnd {blue(a.side[i])} {red(d)} h{i}')
        if a.side[i] == -2:
            a.steps.append(f'rw [bd k] at hit{j}')
        a.add(f'hit{j}',-a.e(i,j,a.side[j]))


def generate(stage):
    a,witnesses,roots,hints = inputs(stage)
    title = ['Every ordinary point hits the six-cycle', 'Incompatible hits at different ends',
             'Equal high colours exclude a positive edge', 'Equal high colours exclude a negative edge'][stage]
    text = header.replace('Two successive one-way crossings',title)
    text = text.replace('lean/sampling.py','lean/hexagon_points.py')
    text = text.replace('RA79.ClauseRules','RA79.HexagonPoint')
    text += f"""theorem Hexagon.point{stage} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{H L : Fin 3 → Ultrafilter X}} (c : Hexagon M b H L) (k : Blue b)
    (r : Red d) (sg : Signs M H L d)"""
    x = len(a.side) + len(witnesses)
    y = x + 1
    if stage == 0:
        text += """ (x : X)
    (h : ∀ i, first M (pure x) (H i) = b)
    (l : ∀ i, first M (pure x) (L i) = 7 - b) : False := by
"""
        for i in range(3):
            a.add(f'unitEq (h {i})',a.e(x,i,2))
            a.add(f'unitEq (l {i})',a.e(x,i+3,-2))
        points = [(x,1),(x,-1),(x,1),(x,-1)]
    elif stage == 1:
        text += """ {x : X}
    (h : first M (pure x) (H 0) = d) (l : first M (pure x) (L 1) = 3 - d) : False := by
"""
        a.add('unitEq h',a.e(x,0,1))
        a.add('unitEq l',a.e(x,4,-1))
        points = [(x,-1),(x,1)]
    else:
        sign = 'd' if stage == 2 else '3 - d'
        text += f""" {{x y : X}}
    (h : first M (pure x) (H 0) = d) (l : first M (pure y) (H 2) = 3 - d)
    (xy : M.L x y = {sign}) : False := by
"""
        a.add('unitEq h',a.e(x,0,1))
        a.add('unitEq l',a.e(y,2,-1))
        a.steps.append('have jxy := orderedJoint ((firstPurePure M x y).trans xy)')
        a.joint(x,y,R[stage-2],'jxy')
        points = [(x,-1),(x,1),(x,-1),(y,1),(y,1),(y,-1)]
    a.steps.extend([f'let x{x} := x', f'let p{x} : Ultrafilter X := pure x'])
    if stage >= 2:
        a.steps.extend([f'let x{y} := y', f'let p{y} : Ultrafilter X := pure y'])
    ring(a)
    for n,(p,d) in enumerate(points):
        fixed(a,p,12+2*n,d)
    graph(a,witnesses)
    text += ''.join('  '+s+'\n' for s in a.steps)
    text += emit(roots,hints,a.proof)
    target = DIR.parent / f'HexagonPoint{stage}.lean'
    target.write_text(text+'\nend RACatalog.S0N2.RA79.PairSamples\n')
    print(stage,len(roots),len(hints),target.stat().st_size,flush=True)


if __name__ == '__main__':
    for stage in sys.argv[1:] or range(4):
        generate(int(stage))
