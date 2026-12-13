"""Reconstruct the simultaneous double-miss contradiction in Lean."""
from itertools import product
import gzip
from late import Late, DIR, red, blue, json, header, emit
from aligned import legal, A, R
import double_miss


class Limited(Late):
    def add(self, term, *lits):
        if lits in self.wanted:
            super().add(term, *lits)


def double():
    with gzip.open(DIR/'rectangle/double_miss.json.gz') as f:
        use, ix, hints = json.load(f)
    wanted = set(ix)
    roots = []
    count = 0

    def add(*c):
        nonlocal count
        if count in wanted:
            roots.append(c)
        count += 1

    double_miss.problem(add,use)
    side = [2,-2,0,-2,0]
    children = [(0,1,1),(0,3,-1)]
    returns = [(0,1,2,1),(0,3,4,-1)]
    pairs = [(2,s,d) for s,d in product((2,-2),R)]
    for i in [1,3,5,7,9,11,13]:
        for d in R:
            pairs.append((i,0,d))
    for i,s,d in pairs:
        s = s or -side[i]
        j = len(side)
        children.append((i,j,d))
        returns.append((i,j,j+1,d) if s==-2 else (j,i,j+1,-d))
        side += [s,0]
    early = len(side)
    copies = []
    for i,j,d in children[:8]:
        copies.append((i,j,d,len(side)))
        side.extend([side[j],0])
    assert (early,len(side)) == (41,57)
    triple = [(57,58,1),(57,59,2),(59,58,2)]
    requests = []
    for h,l,w,d in returns:
        requests.extend((i,w,s,t) for i,s,t in product((h,l),R,R))
    for i,j,d in triple:
        requests.extend((i,j,s,t) for s,t in product(A,A) if legal(d,t,s))
    for i,j,d,u in copies:
        requests.extend((p,u+1,s,t) for p,s,t in product((57+i,u),R,R))

    # No retained clause needs a mark rule at the four uncertain middles.
    reg = [v for v in returns if v[2] not in (6,8,10,12)]
    a = Limited(side,reg,children,[],True,3+len(use))
    a.wanted = set(roots)
    e = a.e
    start = """theorem doubleMissConflict {X : Type*} {M : code.Rep X} {b d : ℕ}
    (k : Blue b) (r : Red d) {p0 p1 p2 p3 p4 : Ultrafilter X}
    (h0 : AtEnd M b p0)
    (v1 : Conditional M p0 p1 p2 b d) (v3 : Conditional M p0 p3 p4 b (3 - d))
    (u0 : first M p0 p1 = 7 - b) (u1 : first M p1 p0 = b)
    (u2 : first M p0 p3 = 7 - b) (u3 : first M p3 p0 = b) : False := by
  classical
  have c1 := v1.mixed
  have c3 := v3.mixed
  have h1 := c1.lo
  have h3 := c3.lo
  have a2 := c1.arch h0
  have a4 := c3.arch h0
  have hidden := hiddenOfPath k r h0 h1 v1.path u0 u1
"""
    for i,j,s in children[2:]:
        w = j+1
        k = blue(-side[j])
        if j <= 15:
            a.steps += [f'obtain ⟨p{j},p{w},v{j}⟩ := conditional (M := M) p{i} {k} {red(s)}',
                        f'have c{j} := v{j}.mixed']
        else:
            a.steps += [f'obtain ⟨p{j},p{w},c{j}⟩ := mixed (M := M) p{i} {k} {red(s)}']
        if i != 2:
            if side[j]==-2:
                a.steps += [f'have a{w} := c{j}.arch h{i}',f'have h{j} := c{j}.lo']
            else:
                a.steps += [f'have a{w} := c{j}.backArch k {red(s)} h{i}',f'have h{j} := a{w}.hi']
            continue
        a.steps += [f'have f{w} := c{j}.wl.escapesLeft {k} c{j}.lo',f'have h{j} := c{j}.lo']
        if side[j] == -2:
            a.joint(i,w,2,f'c{j}.hw')
            a.joint(w,j,2,f'c{j}.wl')
        else:
            a.steps += [f'have rl{j} := c{j}.wl.revBlue (br k)',
                        f'have rh{j} := c{j}.hw.revBlue (br k)',
                        f'rw [bd k] at h{j} rl{j} rh{j}',
                        f'have rr{j} := c{j}.hl.revRed {red(s)}']
            if s==-1:
                a.steps += [f'rw [rd r] at rr{j}']
            a.joint(j,i,-s,f'rr{j}')
            a.joint(j,w,2,f'rl{j}')
            a.joint(w,i,2,f'rh{j}')
    a.start(early)
    for i,j,s,u in [(0,1,-2,'u0'),(1,0,2,'u1'),(0,2,-1,'hidden.left'),
                    (1,2,1,'hidden.right'),(0,3,-2,'u2'),(3,0,2,'u3')]:
        a.add('unitEq '+u,e(i,j,s))
    a.steps += [
        'obtain ⟨x,y,z,sx,sy,sz,exy,exz,ezy⟩ := v1.path.sample',
        '  ((v1.retain F41).and (v3.retain F41))',
        '  ((v13.retain F41).and (v15.retain F41))',
        '  (((v5.retain F41).and (v7.retain F41)).and ((v9.retain F41).and (v11.retain F41)))',
        'let p57 : Ultrafilter X := pure x',
        'let p58 : Ultrafilter X := pure y',
        'let p59 : Ultrafilter X := pure z']
    for (i,j,s),p,q in zip(triple,'xxz','yzy'):
        leg = f'j{p}{q}'
        a.steps.append(f'have {leg} := orderedJoint ((firstPurePure M {p} {q}).trans e{p}{q})')
        a.joint(i,j,s,leg)
    samples = ['sx.1','sx.2','sz.1.1','sz.1.2','sz.2.1','sz.2.2','sy.1','sy.2']
    for (i,j,s,u),pr in zip(copies,samples):
        v = u+1
        a.steps.append(f'obtain ⟨p{u},p{v},t{u}⟩ := {pr}')
        a.copy(57+i,i,j,u,early,s)
        high = side[u]==2
        a.steps += [f'have f{u} := h{u}.escapes {blue(side[u])}',
                    f'have w{v} := t{u}.{"backWindow" if high else "window"} k']
        if high:
            a.joint(v,u,-2,f't{u}.side')
        a.marks(v)
    for z,idx in enumerate(use,60):
        i,j,s,t = requests[idx]
        if i in [57,59] and j in [59,58]:
            leg,k = a.legs[i,j],'k'
        elif i==57:
            leg,k = f'(orderedJoint t{j-1}.mark)','k'
        elif (i,j) in a.legs:
            leg,k = a.legs[i,j],'k'
        else:
            leg,k = f'({a.legs[j,i]}.revBlue k)','(br k)'
        a.witness(z,i,j,s,t,leg,k)
    h = header.replace('Two successive one-way crossings','Two missed conditional companions')
    h = h.replace('lean/sampling.py','lean/double.py').replace('public import Solution.Theory.RA79.ClauseRules',
         'public import Solution.Theory.RA79.Retained\npublic import Solution.Theory.RA79.CrossWitness')
    out = h+start+''.join('  '+s+'\n' for s in a.steps)+emit(roots,hints,a.proof)
    (DIR.parent/'DoubleMissConflict.lean').write_text(out+'\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    double()
