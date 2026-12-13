"""Joint profiles and ordered labels for finite path tests.

Shared by short_cells.py and paired_cells.py. Supply the geometry and
the Lean declaration up to the start of its proof. Each pin is a
four-vertex segment from one endpoint, with fixed internal signs.
A tip consists of a leaf and the unique neighbour of that leaf.
"""
from itertools import combinations, product
import gzip
import json
from sampling import A, R, bad, blue, red, forbidden
from compile_rup import trim, emit


LABEL = {1: 'd', -1: '(3 - d)', 2: 'b', -2: '(7 - b)'}


def diff(d):
    return '(neqR r)' if d == 1 else '(neqR r).symm'


def generate_profile(text, data, tips, pins, demands, hints_file, search=False, *,
                     tip_rule='tip a', sub_rule='Islands.sub a', full='all', isolated=None):
    signs, edges, fixed, adj, comp = data
    m = len(signs)
    classes = range(m)
    marks = dict(enumerate(edges, m))
    def marker(u,v):
        return m + edges.index(tuple(sorted((u,v))))
    width = m + len(edges)
    columns = range(width)
    witnesses = dict(enumerate(demands,width))
    rows = range(width + len(witnesses))
    steps = []
    say = steps.append
    say('have k := a.blue')
    for i in classes:
        say(f'have s{i} : side (V {i}) = {LABEL[signs[i]]} := a.sides {i}')
        if isolated:
            letter, method = ('H', 'h') if i%2 == 0 else ('L', 'l')
            say(f'let p{i} := (E {i//2}).{letter}')
            say(f'have g{i} : represents (V {i}) p{i} := {method} {i//2}')
        else:
            say(f'obtain ⟨p{i},g{i}⟩ := represents.exists (V {i})')
        say(f'have h{i} := g{i}.atEnd')
        say(f'rw [s{i}] at h{i}')
        say(f'have f{i} := h{i}.escapes {blue(signs[i])}')
    for i, j in edges:
        say(f'have e{i}{j} := (a.edges {i} {j}).mpr (by decide)')
        say(f'have e{j}{i} := e{i}{j}.symm')
        if (i, j) in fixed:
            if fixed[i,j] == 1:
                say(f'have fix{j}{i} := fix{i}{j}.flip r')
            else:
                say(f'have fix{j}{i} := fix{i}{j}.flip (rr r)')
                say(f'rw [rd r] at fix{j}{i}')
    for i, j in tips:
        say(f'have tip{i} := {tip_rule} {i} {j} e{i}{j} (by decide) (by decide)')
    for i, j in product(classes, repeat=2):
        if j in comp[i]:
            way = f'.inl ({sub_rule} {i} {j}' if adj[i] <= adj[j] else f'.inr ({sub_rule} {j} {i}'
            say(f'have c{i}_{j} : Comparable (V {i}) (V {j}) := {way} (by decide))')
            say(f'have a{i}_{j} : Islands.Apart (V {i}) (V {j}) := ⟨fun x y ↦ c{i}_{j}.miss t x y⟩')
        elif signs[i] != signs[j] and j not in adj[i]:
            ne = '(neqB k)' if signs[i] == 2 else '(neqB k).symm'
            say(f'have a{i}_{j} : Islands.Apart (V {i}) (V {j}) := Islands.apartNe t '
                f'(by rw [s{i},s{j}]; exact {ne}) (mt (a.edges {i} {j}).mp (by decide))')
    for w, (i, j) in marks.items():
        h, l = (i, j) if signs[i] == 2 else (j, i)
        if isolated:
            say(f'let p{w} := (E {w-m}).W')
            say(f'have sep{w} := (E {w-m}).sep')
        else:
            say(f'obtain ⟨p{w},sep{w}⟩ := orderedSeparator k h{h} h{l} '
                f'(Islands.red t e{h}{l} _ _ g{h} g{l})')
        say(f'have f{w} := sep{w}.free')
        say(f'have w{w} := (sep{w}.arch k).window k')
        if (i,j) in tips or (j,i) in tips:
            tip = f'.inl tip{h}' if (h, l) in tips else f'.inr tip{l}'
            say(f'have st{w} := stamp t ({tip}) s{h} k g{h} g{l} sep{w}')
    for i, j, u, v in pins:
        say(f'have ne{i} : V {i} ≠ V {u} := fun h ↦ (by decide : ({i} : Fin {m}) ≠ {u}) (a.injective h)')
        say(f'have gap{i} : ¬ (graph M base).Adj (V {i}) (V {v}) := mt (a.edges _ _).mp (by decide)')
        say(f'have next{i} := tip{i}.next t e{j}{u} e{u}{v} ne{i} gap{i} fix{u}{j} g{j} g{v}')
        w = marker(u,v)
        sep = f'sep{w}' if signs[u] == 2 else f'⟨h{u},by rwa [bd k],f{w},sep{w}.right,sep{w}.left.trans (bd k).symm⟩'
        say(f'have sNext{i} : Separates M p{u} p{v} p{w} (side (V {i})) := by rw [s{i}]; exact {sep}')
        say(f'have nm{i} := (tip{i}.next_mark t e{j}{u} e{u}{v} ne{i} gap{i} g{j} g{u} g{v} sNext{i}).1.trans s{i}')
    for sign, label in [(2, 'k'), (-2, '(br k)')]:
        indices = [i for i in classes if signs[i] == sign]
        g = 'high' if sign == 2 else 'low'
        say(f'have {g} (P : Ultrafilter X) (d : ℕ) (z : Red d) : ' +
            ''.join(f'¬ Occurs P (V {i}) d → ' for i in indices) + 'False := by')
        say('  intro ' + ' '.join(f'n{i}' for i in indices))
        say(f'  obtain ⟨x,e,u⟩ := Occurs.covers t {label} z (M := M) P')
        say(f'  obtain ⟨i,rfl⟩ := {full} x')
        say('  fin_cases i')
        for i in classes:
            if i in indices:
                say(f'  · exact n{i} u')
            else:
                ne = '(neqB k).symm' if sign == 2 else '(neqB k)'
                say(f'  · exact {ne} (s{i}.symm.trans e)')
    for p, (i, j, d, t) in witnesses.items():
        if isolated and (i >= width or i//2 == j//2 and j < m):
            say(f'obtain ⟨p{p},j{i}_{p},j{j}_{p}⟩ := mixedDemand M k p{i} f{j} '
                f'{A.index(d)} {A.index(t)} (by decide)')
            continue
        if j in marks:
            assert i in marks[j]
            g = f'sep{j}.' + ('left' if signs[i] == 2 else 'right')
        else:
            g = (f'TwoTrees.carry fix{i}{j} g{i} g{j}' if (i,j) in fixed else
                 f'(PathTests.missing h{j} (a{i}_{j}.miss g{i} g{j}))')
        say(f'have chord{p} := orderedJoint ({g})')
        if isolated:
            s = signs[i] if j in marks else signs[j]
            say(f'obtain ⟨p{p},j{i}_{p},j{j}_{p}⟩ := demand k {A.index(s)} {A.index(d)} '
                f'{A.index(t)} chord{p} (by decide)')
            continue
        def small(a):
            h = 'r' if a in R else 'k'
            return f'(by rcases {h} with rfl|rfl <;> decide)'
        say(f'obtain ⟨p{p},j{i}_{p},j{j}_{p}⟩ := chord{p}.witness '
            f'(a := {LABEL[d]}) (b := {LABEL[t]}) {small(d)} {small(t)} '
            '(by rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide)')

    def e(p, q, d):
        return 1 + 4 * (width * p + q) + A.index(d)

    def o(p, i, d):
        return e(p + len(rows), i, d)

    proofs = {}

    def add(proof, *lits):
        if len(set(map(abs, lits))) == len(lits):
            proofs[lits] = proof

    for p in rows:
        for i in classes:
            add(f'present s{i} r p{p}', o(p,i,1), o(p,i,-1), o(p,i,signs[i]))
            if p < m:
                if p in comp[i] or (signs[p] != signs[i] and p not in adj[i]):
                    add(f'blue g{p} a{p}_{i} s{i}', o(p,i,signs[i]))
                    for d in R:
                        add(f'missing t g{p} a{p}_{i} {red(d)}', -o(p,i,d))
                elif p in adj[i]:
                    add(f'notBlue t g{p} e{p}{i} s{i}', -o(p,i,signs[i]))
                    if (p,i) in fixed:
                        d = -fixed[p,i]
                        add(f'wrong t g{p} fix{p}{i} {diff(d)}', -o(p,i,d))
        for d in R:
            for sign, g in [(2,'high'),(-2,'low')]:
                add(f'{g} p{p} _ {red(d)}', *(o(p,i,d) for i in classes if signs[i] == sign))
        for i, j in edges:
            for d, t in product(R, repeat=2):
                if (i,j) in tips or (j,i) in tips:
                    u, v, r, s = (i,j,d,t) if (i,j) in tips else (j,i,t,d)
                    add(f'noTip t tip{u} {red(r)} {red(s)} p{p}', -o(p,u,r), -o(p,v,s))
                elif d == t:
                    add(f'edge t e{i}{j} {red(d)} p{p}', -o(p,i,d), -o(p,j,t))
                elif (i,j) in fixed and d != fixed[i,j]:
                    add(f'fixed t e{i}{j} fix{i}{j} {red(d)} {red(t)} {diff(d)} p{p}',
                        -o(p,i,d), -o(p,j,t))
            def where(z):
                return f'(.inl c{i}_{z})' if z in comp[i] else f'(.inr c{j}_{z})'
            for x, y in product(sorted(comp[i] | comp[j]), repeat=2):
                add(f'blocked t e{i}{j} s{i} s{j} r {where(x)} {where(y)} p{p}',
                    -o(p,i,signs[i]), -o(p,j,signs[j]), -o(p,x,1), -o(p,y,-1))
        for i, j, u, v in pins:
            for d,s,q in bad:
                if s == fixed[u,j]:
                    add(f'against (P := p{p}) (tip{i}.next_occurs t e{j}{u} e{u}{v} ne{i} gap{i} fix{u}{j}) '
                        f'{forbidden(d,s,q)}', -o(p,j,d), -o(p,v,q))
            add(f'unitEq next{i}', e(j,v,fixed[u,j]))
            add(f'unitEq nm{i}', e(j,marker(u,v),signs[i]))
        for w,(i,j) in marks.items():
            for z in (i,j):
                up = signs[z] == 2
                mark = f'sep{w}.' + ('left' if up else 'right')
                win = f'w{w}' if up else f'(w{w}.flip k)'
                add(f'unitEq {mark}',e(z,w,signs[z]))
                if (i,j) in tips or (j,i) in tips:
                    args = '.1 s%d k (a := 7 - b) rfl' % z if up else '.2 s%d (br k) (bd k).symm' % z
                    add(f'forceBlue st{w}{args} p{p}', -e(p,w,-signs[z]), -o(p,z,signs[z]))
                for a,d in product(sorted(comp[z]), R):
                    add(f'noMark t s{z} g{z} {win} {mark} c{z}_{a} {red(d)} p{p}',
                        -e(p,w,d), -o(p,a,d))
        for q in columns:
            add(f'cases4 k r M p{p} f{q}', *(e(p,q,d) for d in A))
            neq = ['neqR r','rb r k','rb r (br k)','rb (rr r) k','rb (rr r) (br k)','neqB k']
            for (d,t),ne in zip(combinations(A,2), neq):
                add(f'Rules.unique (first M p{p} p{q}) ({ne})',-e(p,q,d),-e(p,q,t))
            if q < m:
                for d in (*R, signs[q]):
                    add(f'fromFirst p{p} g{q} {LABEL[d]}', -e(p,q,d), o(p,q,d))
                tag = 'endMark' if signs[q] == 2 else 'endBack'
                add(f'{tag} k p{p} h{q}', -e(p,q,-signs[q]))
                if (p,q) in fixed:
                    add(f'unitEq (TwoTrees.carry fix{p}{q} g{p} g{q})', e(p,q,fixed[p,q]))
                for w,d in product(marks,R):
                    tag = 'markUp' if signs[q] == 2 else 'markDown'
                    add(f'{tag} k {red(d)} p{p} w{w} h{q}', -e(p,w,d), -e(p,q,d),e(q,w,-signs[q]))
            for z in columns:
                for a,d,t in bad:
                    add(f'Rules.forbid {forbidden(a,d,t)} (triangle M p{p} p{q} p{z})',
                        -e(p,q,a),-e(q,z,d),-e(p,z,t))

    def match(p,q,d,guard=False):
        term = '(orderedJoint j)' if guard else f'j{p}_{q}'
        prefix = f'fun j : first M p{p} p{q} = {LABEL[d]} ↦ ' if guard else ''
        lits = [-e(p,q,d)] if guard else []
        if not guard:
            for z in columns:
                for a,s,t in bad:
                    if a == d:
                        add(f'Rules.left {forbidden(a,s,t)} ({term}.after p{z})',-e(q,z,s),-e(p,z,t))
        if d in R:
            back = f'(back {red(d)} {diff(d)} {red(-d)} {term})'
            for i in classes:
                for x,y,a,g in [(p,q,d,term),(q,p,-d,back)]:
                    add(f'{prefix}need {red(a)} s{i} {g}', *lits, -o(x,i,a),o(y,i,signs[i]))
                    add(f'{prefix}either {red(a)} {red(-a)} s{i} {g}', *lits, -o(x,i,-a),o(y,i,signs[i]),o(y,i,a))
    for p,(i,j,d,t) in witnesses.items():
        match(i,p,d)
        match(j,p,t)
    for p,q,d in product(rows,columns,R):
        match(p,q,d,True)

    if isolated:
        isolated.extra(m // 2, e, o, say, add)
    roots = list(proofs)
    if isolated and search:
        isolated.find(roots, hints_file)
        search = False
    if search:
        from pysat.solvers import Solver
        ids = list(range(len(roots)))
        best = None
        for _ in range(8):
            f = [roots[i] for i in ids]
            with Solver(name='g4', bootstrap_with=f, with_proof=True) as solver:
                if solver.solve():
                    raise ValueError('surviving assignment')
                hints = [list(map(int,s.split()[:-1])) for s in solver.get_proof()
                         if not s.startswith('d') and s != '0']
            used, lines = trim(f,hints)
            if best is None or (len(lines),len(ids)) < best[0]:
                best = (len(lines),len(ids)), ids, hints
            ids = [ids[i] for i in used]
        hints_file.write_bytes(gzip.compress(json.dumps(best[1:]).encode(), mtime=0))
    ids, hints = json.loads(gzip.decompress(hints_file.read_bytes()))
    print(hints_file.name,len(roots),len(ids),len(hints),flush=True)
    text += ''.join('  ' + line + '\n' for line in steps)
    text += emit([roots[i] for i in ids], hints, lambda i,lits: proofs[lits])
    text += '\nend RACatalog.S0N2.RA79.PairSamples.CrossingGraph.ShortCell\n'
    return text
