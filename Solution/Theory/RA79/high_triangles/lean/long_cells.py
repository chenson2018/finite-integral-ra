"""Exclude a path on seven or eight vertices with one isolated edge.

Number the path first. Normalize the internal steps near the first leaf
to positive. The R suffix indicates negative steps near the other leaf.
Use --search with python-sat to regenerate the propagation hints.
"""
from pathlib import Path
import sys

from sampling import DIR, header
from cell_profile import LABEL, generate_profile
from short import tree

HERE = Path(__file__).resolve().parent
WITNESSES = {
    '7': [(0,3,1,-1), (0,5,1,1), (0,5,-1,1), (3,11,1,-1), (3,11,-1,1)],
    '7R': [],
    '8': [(0,3,1,-1), (1,6,-1,1), (2,5,1,-1), (4,7,1,-1)],
    '8R': [],
}


def generate(case, search):
    n = int(case[0])
    last = -1 if case.endswith('R') else 1
    signs, edges, fixed, adj, comp = tree(n, False, last)
    signs += (2,-2)
    edges.append((n,n+1))
    adj.extend([{n+1},{n}])
    comp.extend([{n},{n+1}])
    data = signs,edges,fixed,adj,comp
    tips = [(0,1),(n-1,n-2),(n,n+1)]
    pins = [(0,1,2,3),(n-1,n-2,n-3,n-4)]
    text = (header.replace('RA79.ClauseRules','RA79.ShortCellRules')
            .replace('Two successive one-way crossings',f'A path with one isolated edge, case {case}')
            .replace('lean/sampling.py','lean/long_cells.py')
            .replace('RA79.PairSamples\n','RA79.PairSamples.CrossingGraph.ShortCell\n'))
    text += f"""theorem fail{case} {{X : Type*}} [Nonempty X] {{M : code.Rep X}} {{base b d : ℕ}}
    (t : Blue base) {{V : Fin {n+2} → Node M base}}
    (a : PathWithCells {n} false 1 V b) (all : Function.Surjective V) (r : Red d)"""
    for i,j in edges:
        if (i,j) in fixed:
            text += f'\n    (fix{i}{j} : Fixed (V {i}) (V {j}) {LABEL[fixed[i,j]]})'
    text += ' : False := by\n'
    hints = HERE / f'long_cell{case}.json.gz'
    text = generate_profile(text,data,tips,pins,WITNESSES[case],hints,search)
    (DIR.parent / f'LongCell{case}.lean').write_text(text)


if __name__ == '__main__':
    for case in [c for c in sys.argv[1:] if c!='--search'] or WITNESSES:
        generate(case,'--search' in sys.argv)
