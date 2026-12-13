"""Certify two five-vertex paths with zero or one extra edge and two six-vertex paths.

Adapted from short_cells.py. Each test requires only witnesses on missing
crossings between class representatives. Each such witness retains its
own generic profile in both joint comparisons. Use --search with python-sat
to refresh the propagation hints. Normal generation uses the standard library.
"""
from pathlib import Path
import sys

from sampling import DIR, header
from cell_profile import generate_profile, LABEL

HERE = Path(__file__).resolve().parent
# (first endpoint, second endpoint, sign from first, sign from second)
WITNESSES = {
    '55': [(4, 9, -1, -1)],
    '551': [(5, 10, 1, 1), (7, 10, 1, 1), (0, 11, -1, -1),
            (1, 8, -1, 1), (4, 9, -1, -1), (7, 10, -1, -1)],
    '66': [(3, 8, 1, -1), (2, 5, 1, 1), (8, 11, 1, 1)],
    '66R': [(4, 9, 1, -1), (3, 10, 1, -1)]
}


def generate(case, search):
    n = int(case[0])
    extra = int(case == '551')
    s = -1 if case == '66R' else 1
    m = 2 * (n + extra)
    signs = (2, -2) * (n + extra)
    edges = [(i,i+1) for p in (0,n) for i in range(p,p+n-1)] + [(2*n,2*n+1)] * extra
    fixed = {(i,i+1): d for p,d in ((0,1),(n,s)) for i in range(p+1,p+n-2)}
    fixed.update({(j,i): -d for (i,j),d in list(fixed.items())})
    adj = [set() for _ in signs]
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    comp = [{j for j,t in enumerate(adj) if t <= u or u <= t} for u in adj]
    pins = [(p,p+1,p+2,p+3) for p in (0,n)]
    pins += [(p+n-1,p+n-2,p+n-3,p+n-4) for p in (0,n)]
    tips = [(i,j) for i,j,_,_ in pins] + [(2*n,2*n+1)] * extra
    text = (header.replace('RA79.ClauseRules','RA79.PathPairLayout')
            .replace('Two successive one-way crossings', f'Two paths, case {case}')
            .replace('lean/sampling.py', 'lean/paired_cells.py')
            .replace('RA79.PairSamples\n','RA79.PairSamples.CrossingGraph.ShortCell\n'))
    text += f"""theorem pair{case} {{X : Type*}} [Nonempty X] {{M : code.Rep X}} {{base b d : ℕ}}
    (t : Blue base) {{V : Fin {m} → Node M base}}
    (a : PairLayout {n} V b) (r : Red d)"""
    for i,j in edges:
        if (i,j) in fixed:
            text += f'\n    (fix{i}{j} : Fixed (V {i}) (V {j}) {LABEL[fixed[i,j]]})'
    text += ' : False := by\n'
    data = signs, edges, fixed, adj, comp
    hints_file = HERE / f'paired_cell{case}.json.gz'
    text = generate_profile(text, data, tips, pins, WITNESSES[case], hints_file, search,
                            tip_rule='a.tip', sub_rule='a.sub', full='a.full')
    (DIR.parent / f'PathPair{case}.lean').write_text(text)


if __name__ == '__main__':
    for n in [x for x in sys.argv[1:] if x in WITNESSES] or WITNESSES:
        generate(n, '--search' in sys.argv)
