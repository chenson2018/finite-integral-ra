"""Certify the short paths with additional isolated edges.

Use only a few witnesses of ordered comparisons and retain the generic
profiles of their joint samples. Run with --search to refresh the hints
using python-sat. Ordinary regeneration needs only the standard library.

In each two-digit case, the digits count path vertices and isolated
edges, respectively. Cases 5 and 6 each have a single isolated edge.
The column list begins with the path vertices and the two vertices
of each isolated edge, followed by one separator per edge in that
same order. Each witness records two column indices and the labels
from those columns to the witness. The labels 1, -1, 2 and -2 stand
for d, 3-d, b and 7-b, respectively.
"""
from pathlib import Path
import sys

from sampling import DIR, header
from cell_profile import generate_profile
from short import tree

HERE = Path(__file__).resolve().parent
# (first endpoint, second endpoint, sign from first, sign from second)
WITNESSES = {
    5: [(2, 3, -1, -2)],
    6: [(0, 3, 1, -1), (0, 5, -1, 1), (1, 6, -1, 1), (2, 5, 1, -1),
        (2, 7, -1, 1), (3, 6, 1, -1), (4, 7, 1, -1)],
    52: [(1, 9, 1, 1), (1, 10, 1, -1), (1, 10, -1, -1), (2, 10, 1, 1),
         (2, 11, -1, 1), (2, 11, -1, -1), (3, 11, 1, -1), (3, 11, -1, 1),
         (5, 13, 1, 1), (5, 13, -1, -1)],
    53: [(0, 11, 1, 1), (1, 11, 1, -1), (1, 11, -1, 1), (1, 11, -1, -1),
         (2, 12, 1, 1), (2, 12, -1, -1), (2, 13, 1, 1), (2, 13, -1, 1),
         (3, 13, 1, -1), (3, 13, -1, -1), (4, 14, 1, -1)],
    54: [(0, 13, 1, 1), (0, 13, -1, 1), (1, 13, 1, -1), (1, 13, -1, 1),
         (1, 14, -1, -1), (2, 14, -1, -1), (2, 15, -1, 1), (2, 15, -1, -1)],
    62: [(1, 10, 1, -1), (2, 11, -1, 1), (2, 12, -1, 1), (3, 12, 1, 1),
         (0, 3, 1, -1), (0, 3, -1, -1), (1, 6, -1, 1), (1, 6, -1, -1),
         (1, 8, -1, 1), (1, 8, -1, -1), (2, 5, 1, 1)]
}


def generate(case, search):
    n, extra = (case, 1) if case < 10 else divmod(case, 10)
    signs, edges, fixed, adj, comp = tree(n, False, 1)
    signs += (2, -2) * extra
    m = n + 2 * extra
    for i in range(n, m, 2):
        edges.append((i, i + 1))
        adj.extend([{i + 1}, {i}])
        comp.extend([{i}, {i + 1}])
    descriptor = 'one isolated edge' if extra == 1 else f'{extra} isolated edges'
    text = (header.replace('RA79.ClauseRules', 'RA79.ShortCellRules')
            .replace('Two successive one-way crossings', f'A path on {n} vertices and {descriptor}')
            .replace('lean/sampling.py', 'lean/short_cells.py')
            .replace('RA79.PairSamples\n', 'RA79.PairSamples.CrossingGraph.ShortCell\n'))
    text += f"""theorem fail{case} {{X : Type*}} [Nonempty X] {{M : code.Rep X}} {{base b d : ℕ}}
    (t : Blue base) {{V : Fin {m} → Node M base}}
    (a : PathWithCells {n} false {extra} V b) (all : Function.Surjective V) (r : Red d)
    (fix12 : Fixed (V 1) (V 2) d) (fix23 : Fixed (V 2) (V 3) d)"""
    if n == 6:
        text += ' (fix34 : Fixed (V 3) (V 4) d)'
    text += ' : False := by\n'
    tips = [(0, 1), (n - 1, n - 2)] + [(i, i + 1) for i in range(n, m, 2)]
    pins = [] if case == 5 else [(0, 1, 2, 3), (n - 1, n - 2, n - 3, n - 4)]
    data = signs, edges, fixed, adj, comp
    hints_file = HERE / f'short_cell{case}.json.gz'
    text = generate_profile(text, data, tips, pins, WITNESSES[case], hints_file, search)
    (DIR.parent / f'ShortCell{case}.lean').write_text(text)


if __name__ == '__main__':
    for n in [int(x) for x in sys.argv[1:] if x.isdigit()] or WITNESSES:
        generate(n, '--search' in sys.argv)
