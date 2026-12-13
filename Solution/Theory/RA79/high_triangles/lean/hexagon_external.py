"""Reconstruct the first four tests of rectangle/hexextra.py."""
import gzip
import json
import sys

from sampling import DIR, R, emit, header, info
from path_proofs import Graph
from hexagon_points import fixed, graph, ring
import hexextra


def generate(stage):
    with gzip.open(DIR / 'rectangle/hexextra.json.gz') as f:
        indices, hints = json.load(f)[stage]
    formula, data = info(hexextra,stage)
    roots = [formula[i] for i in indices]
    del formula
    witnesses = data.pop('witnesses')
    data['extra'] += len(witnesses)
    a = Graph(**data, witnesses=[])
    a.wanted = set(map(tuple,roots))
    e = a.e
    text = header.replace('Two successive one-way crossings',
                          f'An external probe at a monochromatic edge, test {stage}')
    text = text.replace('lean/sampling.py','lean/hexagon_external.py')
    text = text.replace('RA79.ClauseRules','RA79.HexagonExternalBase')
    x = len(a.side) + len(witnesses)
    y = x+1
    index = stage//2
    low = '3 - d' if index == 0 else 'd'
    edge = 'd' if stage%2 == 0 else '3 - d'
    text += f"""theorem Hexagon.external{stage} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{H L : Fin 3 → Ultrafilter X}} (c : Hexagon M b H L) (k : Blue b)
    (r : Red d) (sg : Signs M H L d) {{x y : X}}
    (xl : ∀ i, first M (pure x) (L i) = 7 - b)
    (yh : ∀ i, first M (pure y) (H i) = b)
    (u : first M (pure x) (H 0) = d) (v : first M (pure y) (L {index}) = {low})
    (xy : M.L x y = {edge}) : Outside M b H L := by
  by_contra none
"""
    for i in range(3):
        a.add(f'unitEq (xl {i})',e(x,i+3,-2))
        a.add(f'unitEq (yh {i})',e(y,i,2))
    a.add('unitEq u',e(x,0,1))
    a.add('unitEq v',e(y,index+3,-R[index]))
    a.steps += [f'let x{x} := x',f'let p{x} : Ultrafilter X := pure x',
                f'let x{y} := y',f'let p{y} : Ultrafilter X := pure y',
                'have jxy := orderedJoint ((firstPurePure M x y).trans xy)']
    a.joint(x,y,R[stage%2],'jxy')
    ring(a)
    for i,j,w,_ in a.returns:
        a.add(f'rb (s{w}.hits k).1 (br k)',-e(i,j,-2))
    for p in range(2):
        for n,s in enumerate(R):
            j = 12 + 4*p + 2*n
            fixed(a,x+p,j,s)
            end = 'High' if a.side[j] == 2 else 'Low'
            a.add(f'Hexagon.forbid{end} none h{j}',
                  *(-e(j,t,a.side[t]) for t in range(6) if a.side[t] == -a.side[j]))
    graph(a,witnesses)
    text += ''.join('  '+s+'\n' for s in a.steps)
    text += emit(roots,hints,a.proof)
    path = DIR.parent / f'HexagonExternal{stage}.lean'
    path.write_text(text+'\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    for stage in sys.argv[1:] or range(4):
        generate(int(stage))
