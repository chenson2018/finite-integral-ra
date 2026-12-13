"""Generate kernel proofs of the two-component exclusions in rectangle/two_trees.py."""
import gzip
import json
import sys
from itertools import combinations, product

from sampling import DIR, R, blue, red, emit
from path_proofs import Graph, intro
from late import LABEL
from traces import Selection
import two_trees


def setup(case, use, indices):
    record = {}
    old = two_trees.sampling

    def save(side, returns, children, witnesses, sink):
        record.update(side=side, returns=returns, children=children, witnesses=witnesses)
        return old(side, returns, children, witnesses, sink=sink)

    two_trees.sampling = save
    try:
        f, _ = two_trees.problem(case, Selection(indices), use)
    finally:
        two_trees.sampling = old
    return record, [f.kept[i] for i in indices]


def generate(case, cert):
    use, indices, proof = cert
    data, roots = setup(case, use, indices)
    side, returns, children, witnesses = data.values()
    # For the conditional choices only the joint sign uses the prescribed
    # coupling. Each blue leg can be taken from a fresh separating middle.
    a = Graph(side, [(h,l,w,0) for h,l,w,_ in returns], children, [], False, len(use))
    a.wanted = set(map(tuple,roots))
    say = a.steps.append
    e = a.e
    n, m = map(int,case[:2])
    ext = {'55d2':2, '661':1}.get(case,0)
    count = n + m + 2*ext
    down = 'd' in case
    pins = [(0,1,2,3), (n-1,n-2,n-3,n-4), (n,n+1,n+2,n+3), (n+m-1,n+m-2,n+m-3,n+m-4)]
    ends = [(i,j) for i,j,_,_ in pins]
    extras = [(n+m+2*i,n+m+2*i+1) for i in range(ext)]
    edges = [(i,i+1) for i in range(n+m-1) if i+1 != n] + extras
    nodes = [f'P {i}' for i in range(n)] + [f'Q {i}' for i in range(m)]
    nodes += [f'X{i}' for i in range(2*ext)]
    parts = [0]*n + [1]*m + [2+i//2 for i in range(2*ext)]
    paths = ["A","B"]
    origin = [0,n] + [i for i,_ in extras]
    text = intro(f'Two disjoint longest paths, test {case}','TwoTreesRules')
    text = text.replace('lean/path_proofs.py','lean/two_tree_proofs.py')
    text = text.replace('open Filter Deletion Rules','open Filter Deletion Rules CrossingGraph CrossingGraph.TwoTrees')
    text += f"""theorem CrossingGraph.TwoTrees.fail{case} {{X : Type*}} [Nonempty X] {{M : code.Rep X}} {{base : ℕ}}
    (t : Blue base) (no : ¬ HasSix M base) {{P Q : ℕ → Node M base}}
    (A : Longest P {n-1}) (B : Longest Q {m-1})
    (split01 : ¬ (graph M base).Reachable (P 0) (Q 0))
    (orient : side (Q 0) = {'7 - ' if down else ''}side (P 0))"""
    for h,(i,j) in enumerate(extras,2):
        x,y = nodes[i],nodes[j]
        text += f"""
    {{{x} {y} : Node M base}} (tip{i} : Tip {x} {y} ∨ Tip {y} {x})
    (side{i} : side {x} = side (P 0))"""
        for s in range(h):
            text += f"\n    (split{s}{h} : ¬ (graph M base).Reachable ({nodes[origin[s]]}) {x})"
    text += ' : False := by\n'
    say('let b := side (P 0)')
    say('have k := side_blue t (P 0)')
    for z,(i,j,u,v) in enumerate(pins):
        path = 'AB'[z//2]
        source = path + ('.reverse' if z%2 else '')
        say(f'have tip{i} : Tip ({nodes[i]}) ({nodes[j]}) := {source}.startTip t no')
        say(f'obtain ⟨d{i},r{i},left{i},right{i}⟩ := {source}.startFixed t no (by decide)')
    say('let d := 3 - d0')
    say('have r : Red d := rr r0')
    for i in range(n+m):
        s = parts[i]
        step = i-origin[s]
        say(f'have side{i} : side ({nodes[i]}) = {LABEL[side[i]]} := by')
        if s and step==0:
            say('  exact orient')
            continue
        say(f'  have h := {paths[s]}.parity t (i := {step}) (by decide)')
        if s:
            say('  rw [orient] at h')
        say('  exact h' + ('.trans (bd k)' if s and down and step%2 else ''))
    for i,j in extras:
        say(f'have edge{i} := tip{i}.elim (fun h ↦ h.1) (fun h ↦ h.1.symm)')
        say(f'have side{j} := (opposite t edge{i}).trans (congrArg (7 - ·) side{i})')
    for i,j in edges:
        if i<n+m:
            say(f'have edge{i} := {paths[parts[i]]}.edge {i-origin[parts[i]]} (by decide)')
    members = [[i] for i in range(count)]
    signed = {}
    if case != '65':
        for z,(i,j) in enumerate(ends+extras):
            u,v = count+2*z,count+2*z+1
            members[i].append(u)
            members[j].append(v)
            src = f'tip{i}.square t r' if i<n+m else f'TwoTrees.square t r tip{i}'
            say(f'obtain ⟨p{i},p{j},p{u},p{v},rep{i},rep{j},rep{u},rep{v},'
                f'j{i}_{j},j{u}_{j},j{u}_{v},j{i}_{v}⟩ := {src}')
            for x,y,d in [(i,j,1),(u,j,-1),(u,v,1),(i,v,-1)]:
                signed[x,y] = f'j{x}_{y}'
                a.joint(x,y,d,signed[x,y])
    for i in range(count):
        if len(members[i]) == 1:
            say(f'obtain ⟨p{i},rep{i}⟩ := represents.exists ({nodes[i]})')
        for u in members[i]:
            say(f'have h{u} := rep{u}.atEnd')
            say(f'rw [side{i}] at h{u}')
    for i,u,d in children:
        j = dict(ends)[i]
        members[j].append(u)
        say(f'obtain ⟨p{u},_,c{u}⟩ := mixed (M := M) p{i} {blue(side[i])} {red(d)}')
        say(f'have rep{u} := TwoTrees.replace t tip{i} rep{i} rep{j} side{i} c{u}.lo ⟨_,{red(d)},c{u}.hl⟩')
        say(f'have h{u} := rep{u}.atEnd')
        say(f'rw [side{j}] at h{u}')
        if side[i] == 2:
            a.joint(i,u,d,f'c{u}.hl')
        else:
            say(f'have rev{u} := c{u}.hl.revRed {red(d)}')
            if d == -1:
                say(f'rw [rd r] at rev{u}')
            a.joint(u,i,-d,f'rev{u}')
    group = {x:i for i,ms in enumerate(members) for x in ms}
    for h,l,w,_ in returns:
        i,j = group[h],group[l]
        edge = f'edge{i}' if i<j else f'edge{j}.symm'
        say(f'obtain ⟨p{w},s{w}⟩ := (rep{h}.neighbour rep{l} t {edge}).2.separation k h{h} h{l}')
        say(f'have a{w} := s{w}.arch k')
        a.add(f'unitEq s{w}.left',e(h,w,2))
        a.add(f'unitEq s{w}.right',e(l,w,-2))
    a.children = []
    a.make()
    if children:
        a.children = children
        for _,_,w,_ in returns:
            a.marks(w)
    for i,xs in enumerate(members):
        for x,y in product(xs,repeat=2):
            a.add(f'unitEq (TwoTrees.same t rep{x} rep{y} side{i})',e(x,y,side[i]))
    def reach(i):
        s = parts[i]
        if s < 2:
            return f'({paths[s]}.reach (i := {i-origin[s]}) (by decide))'
        return '.rfl' if i==origin[s] else f'edge{i-1}.reachable'
    for i,j in combinations(range(count),2):
        if side[i]==side[j]:
            continue
        if (i,j) in edges:
            for x,y in product(members[i],members[j]):
                for u,v in [(x,y),(y,x)]:
                    edge = f'edge{i}' + ('.symm' if u==y else '')
                    leg = f'(rep{u}.neighbour rep{v} t {edge}).2'
                    hi,lo = (x,y) if side[x]==2 else (y,x)
                    if u == hi:
                        term = f'{leg}.redFirst k h{hi} h{lo}'
                    else:
                        term = f'{leg}.redFirst (br k) h{lo} (by rw [bd k]; exact h{hi})'
                    a.add(f'rb ({term}) {blue(side[v])}',-e(u,v,side[v]))
            continue
        s,b = parts[i],parts[j]
        if s==b:
            src = f'absent {paths[s]}.toSegment t no {i-origin[s]} {j-origin[s]} (by decide) (by decide)'
        else:
            src = f'TwoTrees.apart split{s}{b} {reach(i)} {reach(j)}'
        say(f'have na{i}_{j} := {src}')
        for x,y in product(members[i],members[j]):
            h,l = (x,y) if side[x]==2 else (y,x)
            f = f'na{i}_{j}' if x==h else f'(fun u ↦ na{i}_{j} u.symm)'
            term = f'miss{x}_{y}'
            say(f'have {term} := TwoTrees.missing t rep{h} rep{l} side{group[h]} side{group[l]} k {f}')
            for u,v,leg in [(h,l,1),(l,h,2)]:
                a.add(f'unitEq {term}.{leg}',e(u,v,side[v]))
                a.legs[u,v] = f'(orderedJoint {term}.{leg})'
    for h,l,w,_ in returns:
        a.legs[h,w] = f'a{w}.hw'
        a.legs[l,w] = f'(orderedJoint s{w}.right)'
    for z,(i,j,r,s) in enumerate(witnesses,len(side)):
        a.witness(z,i,j,r,s,a.legs[i,j],blue(side[j] or side[i]))
    a.add('unitEq (carry (left0.flip r0) rep2 rep1)',e(2,1,1))
    for i,j,u,v in pins:
        edge = f'edge{j}' if j<u else f'edge{u}.symm'
        for x in members[i]:
            why = f'(nearby t tip{i} {edge} rep{x} rep{j} rep{u} side{i})'
            a.add(f'unitEq {why}.1',e(x,u,side[i]))
            a.add(f'unitEq {why}.2',e(u,x,side[i]))
        ref = f'(carry (left{i}.flip r{i}) rep{u} rep{j})'
        for y in [j,v]:
            for x in members[y]:
                for s,t in [(x,u),(u,x)]:
                    opposite = (s==x) == (y==j)
                    source = f'left{i}' if y==j else f'right{i}'
                    if not opposite:
                        source = f'({source}.flip r{i})'
                    dest = f'(carry {source} rep{s} rep{t})'
                    for d in R:
                        reason = f'TwoTrees.agree (e := {LABEL[d]})'
                        if opposite:
                            reason = f'turn r{i}' if d==1 else f'turnBack r{i}'
                            reason += ' r'
                        a.add(f'{reason} {ref} {dest}',-e(u,j,d),e(s,t,-d if opposite else d))
    for h,l,w,_ in returns:
        i,j = group[h],group[l]
        if (i,j) in extras:
            tip = f'tip{i}'
        elif (i,j) in ends:
            tip = f'(.inl tip{i})'
        elif (j,i) in ends:
            tip = f'(.inr tip{j})'
        else:
            continue
        marks = {h:f's{w}.left',l:f's{w}.right'}
        for x,y in zip(members[i],members[j]) if not children else product(members[i],members[j]):
            if x==h and y==l:
                continue
            mark = f'mark{w}_{x}_{y}'
            say(f'have {mark} := markedBoth t {tip} rep{h} rep{l} rep{x} rep{y} side{i} k s{w}')
            marks[x],marks[y] = f'{mark}.1',f'{mark}.2'
        for x,mk in marks.items():
            a.add(f'unitEq {mk}',e(x,w,side[x]))
        if (i,j) not in extras:
            continue
        for x,y in product(members[i],members[j]):
            u = next(m for m in members[i] if m!=x)
            v = next(m for m in members[j] if m!=y)
            f = 'avoid' if (x==i)==(y==j) else 'avoidOther'
            say(f'have sep{x}_{y} := reorient h{x} h{y} s{w}.free {marks[x]} {marks[y]}')
            say(f'have avoid{x}_{y} := TwoTrees.{f} k r sep{x}_{y} h{u} h{v} {marks[u]} {marks[v]} '
                f'{signed[x,y]} {signed[u,y]} {signed[x,v]}')
            for z,d,s in product(a.rows,R,R):
                a.add(f'prohibit {red(d)} {red(s)} (avoid{x}_{y} p{z})',-e(z,x,d),-e(z,y,s))
    text += ''.join('  '+step+'\n' for step in a.steps)
    text += emit(roots,proof,a.proof)
    path = DIR.parent / f'TwoTrees{case}.lean'
    path.write_text(text+'\nend RACatalog.S0N2.RA79.PairSamples\n')
    print(case,len(roots),len(proof),path.stat().st_size,flush=True)


if __name__ == '__main__':
    with gzip.open(DIR/'rectangle/two_trees.json.gz') as f:
        certs = json.load(f)
    for case in sys.argv[1:] or two_trees.CASES:
        generate(case,certs[case])
