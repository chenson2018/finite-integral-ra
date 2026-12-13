"""Reconstruct the two hidden partner proofs using Lean sampling lemmas."""
from itertools import product
import gzip
import json
import sys

from double import Limited
from late import DIR, blue, red, emit, header
from aligned import legal, A, R

sys.path.insert(0, str(DIR / 'rectangle' / 'hidden'))
import partners


def certificate(stage):
    with gzip.open(DIR / 'rectangle/hidden/partners.json.gz') as f:
        indices, hints = json.load(f)[stage]
    wanted = set(indices)
    roots = []
    count = 0

    def add(*clause):
        nonlocal count
        if count in wanted:
            roots.append(clause)
        count += 1

    partners.problem(stage, add)
    assert len(roots) == len(indices)
    return roots, hints


class Hidden(Limited):
    def far(self, w):
        return 1 + 4 * len(self.side) * len(self.rows) + w

    def marks(self, w):
        e = self.e
        if w not in self.risk:
            super().marks(w)
            # The only uncertain targets used at ordinary windows are low.
            for i, j, s in product(self.rows, self.risk, R):
                if self.risk[j] == -2:
                    self.add(f'HiddenRules.targetDown k {red(s)} p{i} p{j} w{w}',
                             -e(i,w,s), -e(i,j,s), e(j,w,2), -self.far(j))
            return
        for i in self.rows:
            direction = 'Up' if self.risk[w] == 2 else 'Down'
            self.add(f'HiddenRules.far{direction} k M p{i} p{w}',
                     -self.far(w), -e(i,w,-self.risk[w]))
        for i, j, s in product(self.rows, self.probes, R):
            b = self.side[j]
            if b:
                # Only a test at the possible end of this middle needs a guard.
                same = self.risk[w] == b
                name = ('same' if same else 'other') + ('Up' if b == 2 else 'Down')
                guard = [self.far(w)] if same else []
                self.add(f'HiddenRules.{name} k {red(s)} p{i} risk{w} h{j}',
                         -e(i,w,s), -e(i,j,s), e(j,w,-b), *guard)

    def choose(self, i, j, s):
        w = j + 1
        b = self.side[j]
        k = blue(-b)
        self.steps += [f'obtain ⟨p{j},p{w},v{j}⟩ := conditional (M := M) p{i} {k} {red(s)}',
                       f'have c{j} := v{j}.mixed']
        if i != 2:
            if b == -2:
                self.steps += [f'have a{w} := c{j}.arch h{i}', f'have h{j} := c{j}.lo']
            else:
                self.steps += [f'have a{w} := c{j}.backArch k {red(s)} h{i}', f'have h{j} := a{w}.hi']
            return
        self.steps += [f'have risk{w} := c{j}.risk {k}', f'have f{w} := risk{w}.free',
                       f'have h{j} := c{j}.lo']
        if b == -2:
            self.joint(i,w,2,f'c{j}.hw')
            self.joint(w,j,2,f'c{j}.wl')
        else:
            self.steps += [f'have rl{j} := c{j}.wl.revBlue (br k)',
                           f'have rh{j} := c{j}.hw.revBlue (br k)',
                           f'rw [bd k] at h{j} rl{j} rh{j} risk{w}',
                           f'have rr{j} := c{j}.hl.revRed {red(s)}']
            if s == -1:
                self.steps += [f'rw [rd r] at rr{j}']
            self.joint(j,i,-s,f'rr{j}')
            self.joint(j,w,2,f'rl{j}')
            self.joint(w,i,2,f'rh{j}')
        self.marks(w)

    def second_test(self):
        e = self.e
        # The proof only uses the previous theorem on the original path and
        # the positive conditional choice at L, with its path reversed.
        self.steps += ['have path20 := v19.path.reverseMixed (br k) r',
                       'rw [bd k] at path20']
        for i,j,w,d in [(0,1,2,1), (1,0,2,-1), (1,19,20,1)]:
            args = 'r h0 h1 hidden.path' if w == 2 else '(rr r) h19 h1 path20'
            rule = 'high' if i == 0 else 'low'
            for p in self.probes:
                if self.side[p] != self.side[j]:
                    continue
                bi, bj = self.side[i], self.side[j]
                guard = [-e(i,j,bj), -e(j,i,bi), e(i,p,bj), e(p,i,bi)]
                t = f'HiddenRules.{rule} tests sep prev k {args} h{p}'
                if w == 20:
                    # The reoriented red sign is the double reverse.
                    t = 'prior20'
                    if (*guard, e(p,i,d)) in self.wanted:
                        self.steps += [f'have prior20 := HiddenRules.low tests sep prev k {args} h{p}',
                                       'rw [rd r] at prior20']
                self.add(f'HiddenRules.firstOf ({t})', *guard, e(p,i,d))
                self.add(f'HiddenRules.secondOf ({t})', *guard, e(p,w,bi))
        for i,j,s in self.children:
            if not self.side[i]:
                continue
            l = next(l for p,l,t in self.children if p == i and t == -s)
            clause = (-e(i,j,self.side[j]), e(i,l,-s))
            if clause not in self.wanted:
                continue
            k = blue(self.side[i])
            # When the missed child has the reversed sign, normalize the
            # type of the opposite child before applying the sign theorem.
            if s == -1:
                self.steps += [f'have op{j} := opposite {k} (rr r) h{i} v{j} (N := p{l}) (V := p{l+1})',
                               f'rw [rd r] at op{j}', f'have sign{j} := op{j} v{l}']
            else:
                self.steps += [f'have sign{j} := opposite {k} r h{i} v{j} v{l}']
            if self.side[i] == -2:
                self.steps += [f'rw [bd k] at sign{j}']
            self.add(f'HiddenRules.implies sign{j}', *clause)

    def request(self, z, i, j, s, t):
        if i == 65 and j < 63:
            leg, k = f'(orderedJoint t{j-1}.mark)', blue(-self.side[j-1])
        elif (i,j) in self.legs:
            leg, k = self.legs[i,j], 'k'
        else:
            leg, k = f'({self.legs[j,i]}.revBlue k)', '(br k)'
        self.witness(z,i,j,s,t,leg,k)
        if (s,t) in [(1,-2),(2,-1)]:
            assert k == 'k'
            name = 'redBlueWitness' if s == 1 else 'blueRedWitness'
            self.steps[-1] = f'obtain ⟨p{z},q{z}⟩ := HiddenRules.{name} {leg} k r'
        else:
            assert s in R and t in R


def setup(stage):
    if not stage:
        start = """theorem hiddenPartners₀ {X : Type*} {M : code.Rep X} : HiddenPartners M := by
  classical
  intro b d p0 p1 p2 p3 p4 p5 p6 k r hidden left right
  by_contra no
  have deny : first M p3 p0 = d → first M p4 p1 = 3 - d →
      first M p3 p2 = b → first M p4 p2 = 7 - b → False :=
    fun a c e f ↦ no ⟨a,c,e,f⟩
"""
    else:
        start = """theorem hiddenPartners₁ {X : Type*} {M : code.Rep X}
    (tests : PartnerTests M) (sep : ReciprocalSeparation M)
    (prev : HiddenPartners M) (opposite : OppositeSign M)
    {b d : ℕ} {p0 p1 p2 p3 p4 p5 p6 : Ultrafilter X}
    (k : Blue b) (r : Red d) (hidden : HiddenPair M p0 p1 p2 b d)
    (left : Separates M p0 p3 p5 b) (right : Separates M p4 p1 p6 b) :
    first M p0 p3 = d ∧ first M p1 p4 = 3 - d ∧ first M p2 p0 = d ∧
    first M p2 p1 = 3 - d ∧ first M p1 p5 = 3 - d := by
  classical
  by_contra no
  have deny : first M p0 p3 = d → first M p1 p4 = 3 - d → first M p2 p0 = d →
      first M p2 p1 = 3 - d → first M p1 p5 = 3 - d → first M p0 p6 = d → False :=
    fun a c e f g _ ↦ no ⟨a,c,e,f,g⟩
"""
    return start + """  have h0 := hidden.hi
  have h1 := hidden.lo
  have h3 := left.lo
  have h4 := right.hi
  have a2 := hidden.arch
  have a5 := left.arch k
  have a6 := right.arch k
"""


def build(stage):
    roots, hints = certificate(stage)
    use = partners.TESTS[stage]
    side = [2,-2,0,-2,2,0,0]
    returns = [(0,1,2,1),(0,3,5,None),(4,1,6,None)]
    children = []
    choices = [(2,b,s) for b,s in product((2,-2),R)]
    choices.extend((i,0,s) for i,s in product((0,1,3,4,7,9,11,13),R))
    for i,b,s in choices:
        b = b or -side[i]
        j = len(side)
        children.append((i,j,s))
        returns.append((i,j,j+1,s) if b == -2 else (j,i,j+1,-s))
        side += [b,0]
    early = len(side)
    copies = []
    for i,j,s in children[:8]:
        copies.append((i,j,s,len(side)))
        side += [side[j],0]
    assert (early,len(side)) == (47,63)
    triple = [(63,64,1),(63,65,2),(65,64,2)]
    requests = []
    for h,l,w,d in returns:
        requests.extend((i,w,s,t) for i,s,t in product((h,l),R,R))
    for i,j,d in triple:
        requests.extend((i,j,s,t) for s,t in product(A,A) if legal(d,t,s))
    for i,j,d,u in copies:
        requests.extend((p,u+1,s,t) for p,s,t in product((63+i,u),R,R))

    risk = {j+1:side[j] for i,j,s in children if i == 2}
    regular = [v for v in returns if v[2] not in risk]
    a = Hidden(side,regular,children,[],True,3+len(use))
    a.risk = risk
    a.wanted = set(roots)
    e = a.e
    for i,j,s in children:
        a.choose(i,j,s)
    a.start(early)
    for i,j,s,u in [(0,1,-2,'hidden.forward'),(1,0,2,'hidden.backward'),
                    (0,2,-1,'hidden.left'),(1,2,1,'hidden.right'),
                    (0,5,2,'left.left'),(3,5,-2,'left.right'),
                    (4,6,2,'right.left'),(1,6,-2,'right.right')]:
        a.add(f'unitEq {u}',e(i,j,s))
    for i,j,u in [(0,3,'left'),(4,1,'right')]:
        a.add(f'splitRed r ({u}.hits k).1',e(i,j,1),e(i,j,-1))
        a.add(f'splitRed r ({u}.hits k).2',e(j,i,1),e(j,i,-1))
    if stage:
        a.add('deny',-e(0,3,1),-e(1,4,-1),-e(2,0,1),-e(2,1,-1),-e(1,5,-1),-e(0,6,1))
        a.second_test()
    else:
        a.add('deny',-e(3,0,1),-e(4,1,-1),-e(3,2,2),-e(4,2,-2))

    a.steps += [
        'obtain ⟨x,y,z,sx,sy,sz,exy,exz,ezy⟩ := hidden.path.sample',
        '  ((v15.retain F47).and (v17.retain F47))',
        '  ((v19.retain F47).and (v21.retain F47))',
        '  (((v7.retain F47).and (v9.retain F47)).and ((v11.retain F47).and (v13.retain F47)))',
        'let p63 : Ultrafilter X := pure x',
        'let p64 : Ultrafilter X := pure y',
        'let p65 : Ultrafilter X := pure z']
    for (i,j,s),p,q in zip(triple,'xxz','yzy'):
        leg = f'j{p}{q}'
        a.steps.append(f'have {leg} := orderedJoint ((firstPurePure M {p} {q}).trans e{p}{q})')
        a.joint(i,j,s,leg)
    samples = ['sz.1.1','sz.1.2','sz.2.1','sz.2.2','sx.1','sx.2','sy.1','sy.2']
    for (i,j,s,u),pr in zip(copies,samples):
        v = u+1
        a.steps.append(f'obtain ⟨p{u},p{v},t{u}⟩ := {pr}')
        a.copy(63+i,i,j,u,early,s)
        high = side[u] == 2
        a.steps += [f'have f{u} := h{u}.escapes {blue(side[u])}',
                    f'have w{v} := t{u}.{"backWindow" if high else "window"} k']
        if high:
            a.joint(v,u,-2,f't{u}.side')
        a.marks(v)
    for z,idx in enumerate(use,66):
        a.request(z,*requests[idx])
    h = header.replace('Two successive one-way crossings',f'Hidden partners, test {stage}')
    h = h.replace('lean/sampling.py','lean/hidden_partners.py')
    h = h.replace('RA79.ClauseRules','RA79.HiddenPartnerRules')
    out = h + setup(stage) + ''.join('  '+s+'\n' for s in a.steps) + emit(roots,hints,a.proof)
    path = DIR.parent / f'HiddenPartners{stage}.lean'
    path.write_text(out + '\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    for stage in range(2):
        build(stage)
