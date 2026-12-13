"""Reconstruct the orientation, uniform sign and no-star tests of hexagon.py."""
import gzip
import json

from sampling import DIR, blue, emit, header, info, red
from path_proofs import Graph
import hexagon


def generate(stage):
    names = ['HexagonOrdered', 'HexagonOpposite', 'HexagonStar']
    titles = ['The ordered signs around a six-cycle', 'The first edge has no other joint sign',
              'A high probe cannot hit all three low probes']
    with gzip.open(DIR / 'rectangle/hexagon.json.gz') as f:
        indices, hints = json.load(f)[stage]
    formula, data = info(hexagon,stage)
    roots = [formula[i] for i in indices]
    del formula
    witnesses = data.pop('witnesses')
    data['extra'] += len(witnesses)
    a = Graph(**data, witnesses=[])
    a.wanted = set(map(tuple,roots))
    e = a.e
    text = header.replace('Two successive one-way crossings',titles[stage])
    text = text.replace('lean/sampling.py','lean/hexagon_proofs.py')
    text = text.replace('RA79.ClauseRules','RA79.HexagonBase')
    if stage == 0:
        text = text.replace('meta import', 'import Mathlib.Tactic.FinCases\nmeta import')
    name = ['oriented','noOpposite','noStar'][stage]
    text += f"""theorem Hexagon.{name} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{H L : Fin 3 → Ultrafilter X}} (c : Hexagon M b H L) (k : Blue b) (r : Red d)
"""
    if stage == 0:
        text += """    (seed : first M (H 0) (L 0) = d) : Signs M H L d := by
  by_contra denial
"""
        a.add('unitEq seed',e(0,3,1))
    elif stage == 1:
        text += """    (sg : Signs M H L d) (bad : Joint M (H 0) (L 0) (3 - d)) : False := by
"""
    else:
        text += """    (sg : Signs M H L d) {p6 : Ultrafilter X} (h6 : AtEnd M b p6)
    (all : ∀ i, JointRed M p6 (L i)) : False := by
"""
    for i in range(3):
        a.steps.extend([f'let p{i} := H {i}',f'let p{i+3} := L {i}',
                        f'have h{i} := c.high {i}',f'have h{i+3} := c.low {i}'])
    directed = []
    for i in range(3):
        j = 3 + (i+1)%3
        a.steps.append(f'have n{i}{j} : ¬ JointRed M p{i} p{j} := fun a ↦ (c.edges {i} {j-3}).mp a rfl')
        a.add(f'unitEq (PathTests.missing h{j} n{i}{j})', e(i,j,-2))
        for idx in [0,1]:
            j = 3 + (i-idx)%3
            term = f'c.step {j-3}' if idx else f'c.diagonal {i}'
            a.steps.append(f'have e{i}{j} : JointRed M p{i} p{j} := {term}')
            a.add(f'rb (e{i}{j}.redFirst k h{i} h{j}) (br k)',-e(i,j,-2))
            terms = ['back', 'forward'] if idx else ['hl', 'lh']
            sign = -1 if idx else 1
            for h,l,d,field in [(i,j,sign,terms[0]),(j,i,-sign,terms[1])]:
                directed.append((h,l,d))
                if stage:
                    a.add(f'unitEq (sg.{field} {j-3})',e(h,l,d))
    if stage == 0:
        args = [f'(g{i}{j} : first M p{i} p{j} = {"d" if d==1 else "3 - d"})'
                for i,j,d in directed]
        a.steps.append('have excluded')
        a.steps.extend('    '+arg for arg in args)
        a.steps.extend(['    : False := by','  apply denial',
                        '  constructor <;> intro i <;> fin_cases i <;> assumption'])
        a.add('excluded', *[-e(i,j,d) for i,j,d in directed])
    if stage == 2:
        for j in range(3,6):
            a.steps.append(f'have e6{j} := all {j-3}')
            a.add(f'rb (e6{j}.redFirst k h6 h{j}) (br k)', -e(6,j,-2))
    for i,j,w,d in a.returns:
        if not d:
            a.steps.extend([f'obtain ⟨p{w},s{w}⟩ := e{i}{j}.separation k h{i} h{j}',
                            f'have a{w} := s{w}.arch k'])
            a.add(f'unitEq s{w}.left',e(i,w,2))
            a.add(f'unitEq s{w}.right',e(j,w,-2))
    a.make()
    for z,(i,w,u,v) in enumerate(witnesses,len(a.side)):
        joint = f'a{w}.hw' if a.side[i] == 2 else f'(a{w}.wl.revBlue k)'
        a.witness(z,i,w,u,v,joint,blue(a.side[i]))
    for i,s in enumerate(a.side):
        if s != 2:
            continue
        for j,t in enumerate(a.side):
            if t == -2:
                a.add(f'HiddenRules.implies (missReverse k h{i} h{j})', -e(i,j,-2),e(j,i,2))
                a.add(f'HiddenRules.implies (missReverseBack k h{i} h{j})', -e(j,i,2),e(i,j,-2))
    for i,j,d in a.children:
        a.steps.append(f'have hit{j} := c{j}.hitAtEnd {blue(a.side[i])} {red(d)} h{i}')
        if a.side[i] == -2:
            a.steps.append(f'rw [bd k] at hit{j}')
        a.add(f'hit{j}', -e(i,j,a.side[j]))
    if stage == 1:
        a.joint(0,3,-1,'bad')
    text += ''.join('  '+s+'\n' for s in a.steps)
    text += emit(roots,hints,a.proof)
    (DIR.parent / (names[stage] + '.lean')).write_text(
        text + '\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    for i in range(3):
        generate(i)
