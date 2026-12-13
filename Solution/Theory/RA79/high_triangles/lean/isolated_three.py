"""Prove that three isolated cells cannot supply all four targets.

Only the search for deduction hints (--search under lake env) needs CaDiCaL.
The four targets of an ordinary point give the first four joint comparisons.
Each additional request names the edge and the signs on its two new legs.
"""
import gzip
from itertools import product
import json
from pathlib import Path
import sys

from sampling import A, DIR, R, Sampling, bad, blue, emit, forbidden, header, red

REQUESTS = [(0,-1,1), (3,1,-1), (2,-1,1), (0,2,1), (10,-1,1), (10,-1,-1),
            (11,-1,1), (10,2,-1), (12,1,-1), (10,1,1), (18,1,-1), (18,-1,1),
            (13,-1,1), (18,1,1)]
HINTS = Path(__file__).with_suffix('.json.gz')
SIDE = [2,-2]*3 + [0]*3
RETURNS = [(2*i,2*i+1,6+i,0) for i in range(3)]


def support(x,j,d):
    return 3000 + 12*x + 2*j + R.index(d)


def setup():
    s = Sampling(SIDE, RETURNS, [], [], False, 24+5+len(REQUESTS))
    e, add, say = s.e, s.add, s.steps.append
    for i,(u,v,w,_) in enumerate(RETURNS):
        say(f'let c{i} := T.c {i}')
        say(f'let g{i} := c{i}.pick k')
        say(f'let p{u} := g{i}.H')
        say(f'let p{v} := g{i}.L')
        say(f'let p{w} := g{i}.W')
        say(f'have h{u} := g{i}.high.1')
        say(f'have h{v} := g{i}.low.1')
        say(f'have a{w} := g{i}.sep.arch k')
        add(f'unitEq g{i}.sep.left',e(u,w,2))
        add(f'unitEq g{i}.sep.right',e(v,w,-2))
        add(f'denyOfRed (g{i}.sep.hits k).1 (br k)',-e(u,v,-2))
        add(f'denyOfRed (g{i}.sep.hits k).2 k',-e(v,u,2))
    for i,j in product(range(3),repeat=2):
        if i==j:
            continue
        n = f'n{i}{j}'
        say(f'have {n} : c{i} ≠ c{j} := T.c.injective.ne (by decide : ({i} : Fin 3) ≠ {j})')
        add(f'applyOr (g{i}.one_blue g{j} k {n})',e(2*i,j+6,-2),e(2*i+1,j+6,2))
        for b in (2,-2):
            add(f'g{i}.no_equal_blue g{j} k {n} {blue(b)}',-e(6+i,6+j,b),-e(6+j,6+i,b))
        say(f'have m{i}{j} : ¬ JointRed M p{2*i} p{2*j+1} := fun h ↦ Cell.apart {n} '
            f'⟨_,g{i}.high,_,g{j}.low,h⟩')
        add(f'unitEq (PathTests.missing h{2*j+1} m{i}{j})',e(2*i,2*j+1,-2))
        add(f'unitEq (PathTests.missing h{2*i} (fun u ↦ m{i}{j} u.symm))',e(2*j+1,2*i,2))
    s.make()
    for x,i,j in product(s.rows,s.probes,s.probes):
        for a,b,c in bad:
            add(f'Rules.forbid {forbidden(a,b,c)} (triangle M p{x} p{i} p{j})',
                -e(x,i,a),-e(i,j,b),-e(x,j,c))

    def joint(x,y,d,name):
        s.joint(x,y,d,name)
        if d not in R:
            return
        for i in range(6):
            m = i//2
            fn = 'joint_high' if i%2==0 else 'joint_low'
            lemma = f'c{m}.isolated.{fn} k g{m}.high g{m}.low g{m}.sep'
            add(f'{lemma} {red(d)} {name}',-support(x,i,d),-e(y,6+m,-SIDE[i]))
            add(f'{lemma} {red(-d)} ({name}.revRed {red(d)})',
                -support(y,i,-d),-e(x,6+m,-SIDE[i]))

    def ask(z,x,y,d,leg,a,b):
        say(f'obtain ⟨p{z},u{z},v{z}⟩ := demand k {A.index(d)} {A.index(a)} '
            f'{A.index(b)} {leg} (by decide)')
        joint(x,z,a,f'u{z}')
        joint(y,z,b,f'v{z}')
        return [(x,z,a,f'u{z}'),(y,z,b,f'v{z}')]

    z = 9
    for u,v,w,_ in RETURNS:
        for x,a,b in product((u,v),R,R):
            leg = f'a{w}.hw' if x==u else f'(a{w}.wl.revBlue k)'
            ask(z,x,w,SIDE[x],leg,a,b)
            z += 1
    assert z == 33
    say('let p33 : Ultrafilter X := pure T.x')
    for i in range(3):
        add(f'T.split {i}',-support(33,2*i,1),-support(33,2*i,-1))
    edges = []
    members = {i:(i, f'g{i//2}.'+('high' if i%2==0 else 'low')) for i in range(6)}
    for y,(i,d,t) in enumerate([(0,1,'U'),(2,-1,'V'),(5,1,'Y'),(5,-1,'Z')],34):
        say(f'let p{y} := T.{t}')
        say(f'have j{y} := orderedJoint T.{t.lower()}')
        joint(33,y,d,f'j{y}')
        edges.append((33,y,d,f'j{y}'))
        members[y] = i, f'T.h{t}'
        add(f'applyUnit (Supports.of_hit T.h{t} T.{t.lower()})',support(33,i,d))
        for j in range(3):
            fn = 'markUp' if SIDE[i]==2 else 'markDown'
            add(f'({fn} k {red(d)} p33 w{6+j} T.h{t}.1 · T.{t.lower()})',
                -e(33,6+j,d),e(y,6+j,-SIDE[i]))
    for z,(index,a,b) in enumerate(REQUESTS,38):
        edges += ask(z,*edges[index],a,b)
    for x,(i,t) in members.items():
        m = i//2
        fn = 'high' if i%2==0 else 'low'
        for j in range(3):
            eq = f'(g{j}.{fn}_unique k {t})'
            if j==m:
                add(f'unitEq ({eq}.mpr rfl)',e(x,6+j,SIDE[i]))
            else:
                add(f'mt {eq}.mp n{m}{j}',-e(x,6+j,SIDE[i]))
        leg = 'low' if i%2==0 else 'high'
        for d in R:
            add(f'applyUnit (c{m}.isolated.support_{leg} k {t} {red(d)})',support(x,i^1,d))

    for x in s.rows:
        for d in R:
            for side,offset in [('high',0),('low',1)]:
                add(f'T.{side} supplied p{x} {red(d)}',*(support(x,i,d) for i in range(offset,6,2)))
        for i,b in enumerate(SIDE[:6]):
            m = i//2
            fn = 'high' if b==2 else 'low'
            args = f'k g{m}.high g{m}.low g{m}.sep'
            lemma = f'c{m}.isolated'
            add(f'fun h ↦ applyCompulsory ({lemma}.compulsory_{fn} {args} (P := p{x}) h)',
                -e(x,6+m,-b),support(x,i,1),support(x,i,-1))
            for d in R:
                t = support(x,i,d)
                add(f'supportsHit p{x} g{m}.{fn} {red(d)}',-e(x,i,d),t)
                prem = f'({lemma}.supported_{fn} {args} {red(d)})'
                add(f'supportedMark p{x} {prem}',-t,-e(x,6+m,b))
                add(f'supportedSign p{x} {prem}',-t,-e(x,6+m,d))
                if b==2:
                    for f in R:
                        add(f'{lemma}.incompatible (P := p{x}) k {red(d)} {red(f)}',
                            -t,-support(x,i+1,f))
                for j in s.probes:
                    rule = f'{lemma}.joint_{fn} {args}'
                    add(f'jointBlock p{x} p{j} {red(d)} ({rule} {red(d)})',
                        -e(x,j,d),-t,-e(j,6+m,-b))
                    add(f'jointBlockRev p{x} p{j} {red(d)} ({rule} {red(-d)})',
                        -e(x,j,d),-support(j,i,-d),-e(x,6+m,-b))
    return s


def generate():
    s = setup()
    clauses = list(s.proofs)
    if '--search' in sys.argv:
        from directed_search import core
        indices = list(range(len(clauses)))
        for _ in range(5):
            used,hints = core([clauses[i] for i in indices])
            indices = [indices[i] for i in used]
        data = json.dumps([indices,hints],separators=(',',':')).encode()
        HINTS.write_bytes(gzip.compress(data,mtime=0))
    with gzip.open(HINTS) as f:
        indices,hints = json.load(f)
    text = header.replace('Two successive one-way crossings','Three isolated cells are impossible')
    text = text.replace('lean/sampling.py','lean/isolated_three.py')
    text = text.replace('RA79.ClauseRules','RA79.IsolatedThreeRules')
    text = text.replace('open Filter Deletion Rules','open Filter Deletion Rules CrossingGraph')
    text += """theorem CrossingGraph.Cell.noTriple {X : Type*} [Nonempty X] {M : code.Rep X} {b : ℕ}
    (k : Blue b) (supplied : Cell.Supplied M b) (T : Cell.Triple M b) : False := by
  have r : Red 1 := .inl rfl
"""
    text += ''.join('  '+step+'\n' for step in s.steps)
    text += emit([clauses[i] for i in indices],hints,s.proof)
    text += '\nend RACatalog.S0N2.RA79.PairSamples\n'
    (DIR.parent/'IsolatedThree.lean').write_text(text)
    print('Three cells',len(clauses),len(indices),len(hints))


if __name__ == '__main__':
    generate()
