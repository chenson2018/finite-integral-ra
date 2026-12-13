"""Reconstruct the transfer tests used in CrossSeparation in the Lean kernel."""
import gzip
import json
import sys

from sampling import DIR, Sampling, bad, blue, emit, forbidden, header, red

sys.path.insert(0, str(DIR / 'rectangle'))
import transfer


def probes(mode):
    """Follow rectangle/transfer.py, keeping the parent first on red contacts."""
    choices = [(0, -1), (1, 1)]
    extra = [(0, 2, -1, -1), (0, 2, -1, 1), (1, 2, 1, -1)]
    if mode == 'transfer':
        choices += [(3, 1), (3, -1), (9, 1), (9, -1)]
        extra = [
            (1, 6, 1, 1), (1, 6, -1, -1),
            (0, 2, -1, 1), (1, 2, 1, -1),
            (0, 4, 1, -1), (3, 4, 1, -1), (3, 4, -1, 1), (1, 6, 1, -1),
        ]
    elif mode == 'table':
        choices += [(3, -1), (7, -1), (9, 1), (9, -1)]
        extra = [
            (0, 2, -1, 1),
            (0, 4, 1, 1), (0, 4, 1, -1), (0, 4, -1, -1),
            (3, 4, -1, 1), (3, 4, -1, -1),
            (5, 6, -1, -1), (1, 6, 1, 1), (1, 6, 1, -1), (1, 6, -1, 1),
        ]
    side = [2, -2, 0]
    returns = [(0, 1, 2, 1)]
    given, fresh = [], []
    for i, d in choices:
        if mode == 'table' and len(side) == 9:
            side.append(2)
        j = len(side)
        side.extend([-side[i], 0])
        target = given if (i, d) in [(0, -1), (3, -1)] else fresh
        target.append((i, j, d))
        returns.append((i, j, j+1, d) if side[i] == 2 else (j, i, j+1, -d))
    a = Sampling(side, returns, given + fresh, [], mode != 'marks', len(extra))
    a.make(skip=len(given))
    for i, j, d in a.children:
        a.joint(i, j, d, f'c{j}.hl')
    # Each extra row comes from a witness on a blue leg, ordered endpoint first.
    for z, (i, w, r, s) in enumerate(extra, len(side)):
        leg = f'a{w}.hw' if side[i] == 2 else f'(a{w}.wl.revBlue k)'
        a.steps.append(f'obtain ⟨p{z},q{z}⟩ := {leg}.redWitnessRow {blue(side[i])} {red(r)} {red(s)}')
        for x, sign, part in [(i, r, 1), (w, s, 2)]:
            for u, v, t in bad:
                if u == sign:
                    for k in a.probes:
                        a.add(f'Rules.left {forbidden(u,v,t)} (q{z} p{k}).{part}',
                              -a.e(z,k,v), -a.e(x,k,t))
    return a


def generate(mode):
    with gzip.open(DIR / 'rectangle/transfer.json.gz') as f:
        indices, hints = json.load(f)[mode]
    formula = transfer.problem(mode)
    roots = [formula[i] for i in indices]
    a = probes(mode)
    name = {'marks': 'Marks', 'table': 'Table', 'transfer': 'Step'}[mode]
    title = {'marks': 'Return marks at the companion',
             'table': 'Transfer table when the first probe misses its companion',
             'transfer': 'Transfer of separation to a companion'}[mode]
    s = header.replace('Two successive one-way crossings', title).replace(
        'lean/sampling.py', 'lean/transfer_proofs.py').replace(
        'meta import', 'public import Solution.Theory.RA79.CrossSeparation\nmeta import')
    j = {'marks': None, 'table': 7, 'transfer': 9}[mode]
    params = '' if j is None else f' p{j} p{j+1}'
    s += f"""theorem transfer{name} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{p0 p1 p2 p3 p4{params} : Ultrafilter X}} (k : Blue b) (r : Red d)
    (u : FailedReturn M p0 p1 p2 b d) (v3 : Conditional M p0 p3 p4 b (3 - d))"""
    if mode == 'table':
        s += '\n    (miss : first M p0 p3 = 7 - b)'
        a.add('unitEq miss', a.e(0,3,-2))
    if mode == 'transfer':
        s += '\n    (failure : ¬ ∃ S, Separates M p0 p3 S b)'
    if j is not None:
        s += f'\n    (v{j} : Conditional M p3 p{j} p{j+1} (7 - b) (3 - d))'
    # Some conjunctions in the original calculation give more entries than
    # the corresponding field of SeparationTests. Keep only the required ones.
    need = {'marks': [0,1,2], 'table': [1,2,4,5,6,8,9], 'transfer': [2,3,4,5]}[mode]
    goals = []
    for literal in formula[-1]:
        assert literal < 0
        i, t, d = a.decode(literal)
        label = {1: 'd', -1: '3 - d', 2: 'b', -2: '7 - b'}[d]
        goals.append(f'first M p{i} p{t} = {label}')
    s += ' :\n    ' + ' ∧\n    '.join(goals[i] for i in need) + """ := by
  by_contra denial
  have h0 := u.sides.hi
  have h1 := u.sides.lo
  have a2 : Arch M p0 p1 p2 b d := ⟨h0,h1,orderedJoint u.forward,u.sides.hw,u.sides.wl⟩
  have c3 := v3.mixed
  have h3 := c3.lo
  have a4 := c3.arch h0
"""
    if j is not None:
        s += f"""  have c{j} := v{j}.mixed
  have a{j+1} := c{j}.backArch k (rr r) h3
  have h{j} := a{j+1}.hi
"""
    if mode == 'table':
        s += """  -- The auxiliary high probe can be chosen arbitrarily.
  let p9 := p0
  have h9 : AtEnd M b p9 := h0
"""
    l, failure = (3, 'failure') if mode == 'transfer' else (1, 'u.failure')
    s += f"""  have noSep (P : Ultrafilter X) (f : Escapes P) (left : first M p0 P = b)
      (right : first M p{l} P = 7 - b) : False := {failure} ⟨P,h0,h{l},f,left,right⟩
  have excluded"""
    for i, goal in enumerate(goals):
        var = 'g' if i in need else '_g'
        s += f'\n      ({var}{i} : {goal})'
    s += ' : False :=\n    denial ⟨' + ','.join(f'g{i}' for i in need) + '⟩\n'
    a.add('excluded', *formula[-1])
    for w in a.probes:
        a.add(f'noSep p{w} f{w}', -a.e(0,w,2), -a.e(l,w,-2))
    a.add('unitEq u.forward', a.e(0,1,1))
    a.add('unitEq u.backward', a.e(1,0,-1))
    a.add('unitEq u.mark', a.e(0,2,-1))
    s += ''.join('  '+t+'\n' for t in a.steps)
    s += emit(roots, hints, a.proof)
    (DIR.parent / f'Transfer{name}.lean').write_text(s + '\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    for case in ['marks', 'table', 'transfer']:
        generate(case)
