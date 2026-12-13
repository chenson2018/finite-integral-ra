"""Lean proofs for the ordered tests in parallel/islands.py."""
import gzip
from itertools import combinations, product
import json
import sys

from sampling import DIR, R, blue, red, emit
from path_proofs import Graph, intro
from late import LABEL
from traces import Selection
import islands


def layout(case):
    m = int(case[0])
    extra = 'true' if case[-1]=='L' else 'false'
    n = int(case[-1]) if case[-1].isdigit() else 1
    return m,extra,n


def formula(case,ids,use):
    f = islands.problem(case, Selection(ids), use)
    return [f.kept[i] for i in ids]



def generate(case,cert):
    use,ids,proof = cert
    roots = formula(case,ids,use)
    side,returns,children,requests,facts = islands.setup(case)
    _,edges,adj = islands.graph(case)
    m,extra,n = layout(case)
    N = len(adj)
    actual = [(h,l,w,d) for h,l,w,d in returns if not d]
    a = Graph(side,returns,children,[],False,len(use))
    a.wanted = set(map(tuple,roots))
    say = a.steps.append
    e = a.e
    tag = case
    text = intro(f'A path with isolated edges, test {case}','IslandRules')
    text = text.replace('lean/path_proofs.py','lean/island_proofs.py')
    text = text.replace('open Filter Deletion Rules','open Filter Deletion Rules CrossingGraph CrossingGraph.Islands CrossingGraph.TwoTrees')
    text += f"""theorem CrossingGraph.Islands.test{tag} {{X : Type*}} [Nonempty X] {{M : code.Rep X}}
    {{base b : ℕ}} {{V : Fin {N} → Node M base}} (t : Blue base) (a : PathWithCells {m} {extra} {n} V b)"""
    text += ' : False := by\n'
    say('have k := a.blue')
    for i in range(N):
        say(f'obtain ⟨p{i},rep{i}⟩ := represents.exists (V {i})')
        say(f'have side{i} : side (V {i}) = {LABEL[side[i]]} := a.sides {i}')
        say(f'have h{i} : AtEnd M {LABEL[side[i]]} p{i} := by rw [← side{i}]; exact rep{i}.atEnd')
    for i,j in edges:
        say(f'have ed{i}_{j} := (a.edges {i} {j}).mpr (by decide)')
    def edge(i,j):
        return f'ed{i}_{j}' if i<j else f'ed{j}_{i}.symm'
    for i,u in enumerate(adj):
        if len(u)==1:
            say(f'have leaf{i} := Islands.leaf a {i} {next(iter(u))} (by decide)')
    for i,j in combinations(range(N),2):
        if side[i]!=side[j] and j not in adj[i]:
            say(f'have na{i}_{j} : ¬ (graph M base).Adj (V {i}) (V {j}) := fun g ↦ '
                f'(by decide : ¬ cellsAdj {m} {extra} {i} {j}) ((a.edges {i} {j}).mp g)')
            ne = f'(by rw [side{i},side{j}]; exact ' + ('neqB k)' if side[i]==2 else '(neqB k).symm)')
            say(f'have diff{i}_{j} := apartNe t {ne} na{i}_{j}')
            say(f'have miss{i}_{j} := PathTests.missing h{j} (diff{i}_{j}.miss rep{i} rep{j})')
            a.legs[i,j] = f'(orderedJoint miss{i}_{j})'
    for i,u in enumerate(adj):
        if len(u)!=1:
            continue
        j = next(iter(u))
        for h in sorted(adj[j]-{i}):
            for v in sorted(adj[h]-{j}):
                key = f'{i}_{j}_{h}_{v}'
                absent = f'na{i}_{v}' if i<v else f'(fun u ↦ na{v}_{i} u.symm)'
                say(f'obtain ⟨d{key},r{key},left{key},right{key}⟩ := leaf_fixed t leaf{i} '
                    f'{edge(i,j)} {edge(j,h)} {edge(h,v)} {absent}')
                if i==0 and h==2 and v==3:
                    say(f'let d := d{key}')
                    say(f'have r : Red d := r{key}')
                    a.add(f'unitEq (carry left{key} rep1 rep2)',e(1,2,1))
                ref = f'(carry (left{key}.flip r{key}) rep{h} rep{j})'
                for p,q,leg in [(j,h,'left'),(h,v,'right'),(v,h,'right')]:
                    source = f'{leg}{key}' if p!=v else f'(right{key}.flip r{key})'
                    why = f'(carry {source} rep{p} rep{q})'
                    for d in R:
                        term = f'TwoTrees.agree (e := {LABEL[d]})' if p==v else (
                            ('turn' if d==1 else 'turnBack') + f' r{key} r')
                        a.add(f'{term} {ref} {why}',-e(h,j,d),e(p,q,d if p==v else -d))
    for h,l,w,_ in actual:
        say(f'obtain ⟨p{w},s{w}⟩ := (rep{h}.neighbour rep{l} t {edge(h,l)}).2.separation k h{h} h{l}')
        say(f'have a{w} := s{w}.arch k')
        a.add(f'unitEq s{w}.left',e(h,w,2))
        a.add(f'unitEq s{w}.right',e(l,w,-2))
    a.make()
    for z,idx in enumerate(use,len(side)):
        i,j,d,r = requests[idx]
        k = blue(side[j]) if j<N and i<N else 'k'
        a.witness(z,i,j,d,r,a.legs[i,j],k)
    a.graph_clauses()
    classes = {i:{i:0} for i in range(N)}
    fresh = len(a.rows)*len(side)*4
    def choices(j,options,i,d):
        nonlocal fresh
        opts = sorted(options)
        classes[j] = {}
        for g in opts:
            fresh += 1
            classes[j][g] = fresh
        clause = tuple(classes[j].values())
        if clause not in a.wanted:
            return
        names = [f'n{u}' for u in opts]
        prop = ' → '.join([f'¬ represents (V {u}) p{j}' for u in opts]+['False'])
        say(f'have choices{j} : {prop} := by')
        say('  intro '+' '.join(names))
        say(f'  obtain ⟨w,g,h⟩ := companion a t {blue(side[i])} {i} rep{i} side{i} {red(d)} c{j}')
        cond = f'cellsAdj {m} {extra} {i} w.val'
        cover = ' ∨ '.join(f'w = {u}' for u in opts)
        say(f'  have all : ∀ w : Fin {N}, {cond} → {cover} := by decide')
        say('  rcases all w g with '+'|'.join('rfl' for _ in opts))
        for z in names:
            say(f'  · exact {z} h')
        a.add(f'choices{j}',*clause)
    for i,j,d in children:
        choices(j,adj[i],i,d)
    # Clause arguments are memberships for the nonconstant classes only.
    prepared=set()
    for i,j in combinations(classes,2):
        for g,u in classes[i].items():
            for h,v in classes[j].items():
                prefix = [-w for w in (u,v) if w]
                fixed = '' if u else f' rep{i}' + ('' if v else f' rep{j}')
                def add(term,*lits):
                    a.add(term+fixed,*prefix,*lits)
                if side[i]==side[j]:
                    if adj[g]<=adj[h] or adj[h]<=adj[g]:
                        key = f'comp{g}_{h}'
                        if key not in prepared:
                            p,q = (g,h) if adj[g]<=adj[h] else (h,g)
                            say(f'have {key} := (apartComp t (Islands.sub a {p} {q} (by decide)))'
                                + ('.flip' if p!=g else ''))
                            prepared.add(key)
                        add(f'{key}.left p{i} h{j}',e(i,j,side[j]))
                        add(f'{key}.right p{j} h{i}',e(j,i,side[i]))
                elif h not in adj[g]:
                    why = f'diff{g}_{h}' if g<h else f'diff{h}_{g}.flip'
                    add(f'{why}.left p{i} h{j}',e(i,j,side[j]))
                else:
                    add(f'Islands.hit t {edge(g,h)} {blue(side[j])} p{i} p{j}',-e(i,j,side[j]))
                    if len(adj[g])==len(adj[h])==1:
                        for z in a.rows:
                            add(f'Islands.common t leaf{g} leaf{h} {edge(g,h)} p{z} h{i} h{j}',
                                e(z,i,side[i]),e(z,j,side[j]))
    text += ''.join('  '+step+'\n' for step in a.steps)
    text += emit(roots,proof,a.proof)
    target = DIR.parent / f'Island{tag}.lean'
    target.write_text(text+'\nend RACatalog.S0N2.RA79.PairSamples\n')
    print(case,len(roots),len(proof),target.stat().st_size,flush=True)


if __name__ == '__main__':
    with gzip.open(DIR/'parallel/islands.json.gz') as f:
        certs=json.load(f)
    for c in sys.argv[1:] or ('7L','8L','72','82','63'):
        generate(c,certs[c])
