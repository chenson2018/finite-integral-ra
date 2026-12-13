"""Proofs for the three finite tests on one-way crossings.

The generators target rectangle/forced.py and rectangle/hidden/{negative,positive}.py.
A path H,Z,L is sampled together with actual conditional targets at its three points.
"""
from itertools import product
import gzip
import json
import sys

from sampling import DIR, R, bad, blue, red, forbidden, header, emit
from late import Late

sys.path.insert(0, str(DIR / 'rectangle/hidden'))
import forced, negative, positive


class PathTest(Late):
    def add(self, term, *lits):
        if lits in self.wanted:
            super().add(term, *lits)

    def path(self, rows, early, copies):
        # The path and its chord are all from the same coupling. Each sample
        # retains its own target choices, with rows fixed on the initial probes.
        out = self.steps
        x,y,z = rows
        sample = {0:x,1:y,8:z}
        predicates = []
        for i in sample:
            requests = [f'(fix{j} F{early})' if j == u else f'(v{j}.retain F{early})'
                        for p,j,d,u,w in copies if p==i]
            if not requests:
                predicates.append(f'(genericRow M p{i} F{early})')
            else:
                v = requests.pop()
                for s in reversed(requests):
                    v = f'({s}.and {v})'
                predicates.append(v)
        out.append('obtain ⟨x,y,z,g0,g1,g8,exy,exz,ezy⟩ := path.sample')
        out.extend('  '+p for p in predicates)
        for n,s in zip(rows,'xyz'):
            out.append(f'let p{n} : Ultrafilter X := pure {s}')
        for i,j,k,s in [(x,y,-2,'xy'),(x,z,1,'xz'),(z,y,1,'zy')]:
            out.append(f'have j{s} := orderedJoint ((firstPurePure M {s[0]} {s[1]}).trans e{s})')
            self.joint(i,j,k,'j'+s)
        for i,t in sample.items():
            group = [c for c in copies if c[0]==i]
            if not group:
                self.inherit(t,i,early,f'g{i}')
            for q,(_,j,d,u,w) in enumerate(group):
                access = f'g{i}'+'.2'*q+('.1' if q+1<len(group) else '')
                names = f'p{u},' if u!=j else ''
                out.append(f'obtain ⟨{names}p{w},t{w}⟩ := {access}')
                if not q:
                    self.inherit(t,i,early,f't{w}.oldP')
                high = self.side[u]==2
                if u!=j:
                    self.inherit(u,j,early,f't{w}.oldU')
                    accessor = 'backTarget k' if high else 'target'
                    out.append(f'have h{u} := t{w}.{accessor}')
                    out.append(f'have f{u} := h{u}.escapes {blue(self.side[u])}')
                self.inherit(w,j+1,early,f't{w}.oldV')
                self.add(f'unitEq t{w}.sign',self.e(t,u,d))
                self.add(f'unitEq t{w}.mark',self.e(t,w,-self.side[u]))
                out.append(f'have f{w} := t{w}.free')
                out.append(f'have w{w} := t{w}.{"backWindow" if high else "window"} k')
                self.joint(w,u,-self.side[u],f't{w}.side')
                self.marks(w)

    def middle(self,j):
        self.steps.extend([f'have c{j} := v{j}.mixed',
                           f'have f{j+1} := c{j}.wl.escapesLeft {blue(-self.side[j])} c{j}.lo',
                           f'have h{j} := c{j}.lo'])
        if self.side[j]==2:
            self.steps.append(f'rw [bd k] at h{j}')
        self.joint(8,j+1,-self.side[j],f'c{j}.hw')
        self.joint(j+1,j,-self.side[j],f'c{j}.wl')

    def separator(self,i,j,w):
        self.steps.extend([f'have f{w} := s{w}.free',
                           f'have wl{w} := (JointPath.ofSeparator k (Eq.refl (first M p{i} p{j})) s{w}.left s{w}.right).sides.2.2',
                           f'have w{w} := lateWindow k h{j} s{w}.left wl{w}'])
        self.joint(i,w,2,f'(orderedJoint s{w}.left)')
        self.joint(w,j,2,f'wl{w}')
        self.marks(w)

    def witnesses_on_path(self, requests, base):
        for q,(i,j,r,s,name,colour) in enumerate(requests,base):
            if s==-2:
                # On x→z the two requested labels are the opposite red and
                # the reverse blue. Use the general witness rule.
                self.steps.extend([
                    f'obtain ⟨p{q},q{q}⟩ := {name}.witnessRowOfLegal (a := 3 - d) (b := 7 - b)',
                    '  (by rcases r with rfl|rfl <;> decide) (by rcases k with rfl|rfl <;> decide)',
                    '  (by rcases r with rfl|rfl <;> rcases k with rfl|rfl <;> decide)'])
                for x,d,leg in [(i,r,1),(j,s,2)]:
                    for a,b,c in bad:
                        if a==d:
                            for k in self.probes:
                                self.add(f'leftRev {forbidden(a,b,c)} (q{q} p{k}).{leg}',
                                         -self.e(x,k,c),-self.e(q,k,b))
            else:
                self.witness(q,i,j,r,s,name,colour)


def schema(src):
    side = [2,-2,0,-2,0,2,0,0,0]
    returns = [(0,1,2,1),(0,3,4,-1)]
    children = [(0,1,1),(0,3,-1)]
    if src is negative:
        side += [2,0,-2,0,2,0,2,0,-2,0]
        children += [(8,9,-1),(8,11,-1),(1,13,-1)]
        returns += [(13,1,14,1)]
        return side,returns,children,15,[(1,13,-1,15,16),(0,3,-1,17,18)],(19,20,21),22
    if src is forced:
        side.append(-2)
    for b,d in product((-2,) if src is forced else (2,-2),R):
        children.append((8,len(side),d))
        side.extend([b,0])
    for i,d in product((1,3,5,9) if src is forced else (1,3,5,9,11,13,15),R):
        j = len(side)
        children.append((i,j,d))
        returns.append((i,j,j+1,d) if side[i]==2 else (j,i,j+1,-d))
        side.extend([-side[i],0])
    early = len(side)
    copies = []
    for p in (0,1,8):
        for i,j,d in children:
            if i==p:
                u = j
                if (j!=1 if src is forced else p!=0):
                    u = len(side)
                    side.append(side[j])
                copies.append((i,j,d,u,len(side)))
                side.append(0)
    n = len(side)
    x = n if src is forced else n+7
    return side,returns,children,early,copies,(x,x+1,x+2),x+3 if src is forced else n


def begin(src):
    if src is forced:
        theorem = """theorem OneWay.forced {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p3 p4 p8 p9 p5 p7 p6 : Ultrafilter X}
    (k : Blue b) (r : Red d) (o : OneWay M p0 p1 b d)
    (f8 : Escapes p8) (path : JointPath M p0 p1 p8 (7 - b) d)
    (s7 : Separates M p0 p9 p7 b) (s6 : Separates M p5 p1 p6 b)
    (v3 : Conditional M p0 p3 p4 b (3 - d)) (miss : first M p0 p3 = 7 - b) :
    False := by
  classical
  have h9 := s7.lo
  have h3 := v3.mixed.lo
"""
    elif src is negative:
        theorem = """theorem OneWay.negative {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p3 p4 p8 p5 p6 p7 p13 p14 : Ultrafilter X}
    (k : Blue b) (r : Red d) (o : OneWay M p0 p1 b d)
    (f8 : Escapes p8) (path : JointPath M p0 p1 p8 (7 - b) d)
    (v3 : Conditional M p0 p3 p4 b (3 - d)) (s6 : Separates M p5 p1 p6 b)
    (s7 : Separates M p0 p3 p7 b) (v13 : Conditional M p1 p13 p14 (7 - b) (3 - d))
    (det : Red (first M p1 p13) ∨ Red (first M p13 p1)) :
    first M p0 p3 = 3 - d ∧ first M p3 p0 = d := by
  classical
  by_contra denied
  have fail : first M p3 p0 = d → first M p0 p3 = 3 - d → False :=
    fun nh hn ↦ denied ⟨hn,nh⟩
  have hit : first M p1 p13 = b → first M p13 p1 = 7 - b → False := by
    intro lj jl
    rcases det with e|e
    · exact rb e k lj
    exact rb e (br k) jl
  have h3 := s7.lo
"""
    else:
        theorem = """theorem OneWay.positive {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p3 p8 p5 p6 p7 : Ultrafilter X}
    (k : Blue b) (r : Red d) (o : OneWay M p0 p1 b d)
    (f8 : Escapes p8) (path : JointPath M p0 p1 p8 (7 - b) d)
    (s6 : Separates M p5 p1 p6 b) (s7 : Separates M p0 p3 p7 b)
    (hn : first M p0 p3 = 3 - d) (nh : first M p3 p0 = d) : False := by
  classical
  have h3 := s7.lo
  obtain ⟨p4,v3,fix3⟩ := orderedRetained k (rr r) h3 hn
"""
    return theorem + """  have h0 := o.hi
  have h1 := o.lo
  have h5 := s6.hi
  obtain ⟨p2,v1,fix1⟩ := orderedRetained k r h1 o.forward
  have c1 := v1.mixed
  have c3 := v3.mixed
  have a2 := c1.arch h0
  have a4 := c3.arch h0
"""


def generate(src):
    path = src.HERE / (src.__name__+'.json')
    if src is positive:
        with gzip.open(str(path)+'.gz') as f:
            ix,hints = json.load(f)
    else:
        ix,hints = json.loads(path.read_text())
    formula = src.problem()
    roots = [formula[i] for i in ix]
    del formula
    side,returns,children,early,copies,rows,base = schema(src)
    a = PathTest(side,returns,children,[],False,17 if src is forced else 10)
    a.wanted = set(map(tuple, roots))
    e = a.e
    text = header.replace('Two successive one-way crossings', 'A coupled path at a one-way crossing')
    text = text.replace('lean/sampling.py','lean/one_way.py')
    text = text.replace('public import Solution.Theory.RA79.ClauseRules',
        'public import Solution.Theory.RA79.OrderedRetained\npublic import Solution.Theory.RA79.Reciprocity')
    text += begin(src)
    a.separator(5,1,6)
    a.separator(0,9 if src is forced else 3,7)
    a.joint(0,8,1,'path.sides.2.1')
    a.joint(8,1,1,'path.sides.2.2')
    for i,j,s in children[2:]:
        b = blue(-side[j])
        if not (src is negative and j==13):
            a.steps.append(f'obtain ⟨p{j},p{j+1},v{j}⟩ := conditional (M := M) p{i} {b} {red(s)}')
        if i==8:
            a.middle(j)
        else:
            w = j+1
            a.steps.append(f'have c{j} := v{j}.mixed')
            if side[i]==2:
                a.steps.extend([f'have h{j} := c{j}.lo',f'have a{w} := c{j}.arch h{i}'])
            else:
                a.steps.extend([f'have a{w} := c{j}.backArch k {red(s)} h{i}',f'have h{j} := a{w}.hi'])
    a.start(early)
    a.path(rows,early,copies)
    facts = [(0,1,1,'o.forward'),(1,0,2,'o.backward'),(0,7,2,'s7.left'),
             (9 if src is forced else 3,7,-2,'s7.right'),(5,6,2,'s6.left'),(1,6,-2,'s6.right')]
    x,y,z = rows
    if src is negative:
        a.add('fail',-e(3,0,1),-e(0,3,-1))
        a.add('hit',-e(1,13,2),-e(13,1,-2))
        for i,j,p in [(0,3,'s7'),(5,1,'s6')]:
            a.add(f'splitRed r ({p}.hits k).1',e(i,j,1),e(i,j,-1))
            a.add(f'splitRed r ({p}.hits k).2',e(j,i,1),e(j,i,-1))
        requests = [
            (x,z,-1,1,'jxz',None), (z,y,-1,1,'jzy',None),
            (15,16,-1,1,'(t16.backSide k)','k'), (15,16,-1,-1,'(t16.backSide k)','k'),
            (x,18,-1,1,'(orderedJoint t18.mark)','k'),
            (x,18,-1,-1,'(orderedJoint t18.mark)','k'),
            (17,18,1,1,'(t18.side.revBlue k)','(br k)')]
    elif src is forced:
        facts.append((0,3,-2,'miss'))
        requests = [
            (x,y,1,1,'jxy','(br k)'),
            (0,2,-1,1,'a2.hw','k'), (0,2,-1,-1,'a2.hw','k'),
            (0,4,1,-1,'a4.hw','k'),
            (3,4,1,1,'(a4.wl.revBlue k)','(br k)'),
            (3,4,-1,1,'(a4.wl.revBlue k)','(br k)'),
            (3,4,-1,-1,'(a4.wl.revBlue k)','(br k)'),
            (16,17,-1,1,'a17.hw','k'),
            (20,21,1,1,'a21.hw','k'), (20,21,-1,-1,'a21.hw','k'),
            (9,27,1,-1,'(a27.wl.revBlue k)','(br k)'),
            (9,29,1,1,'(a29.wl.revBlue k)','(br k)'),
            (x,30,-1,1,'(orderedJoint t30.mark)','k'),
            (x,32,1,-1,'(orderedJoint t32.mark)','k')]
    else:
        facts += [(0,3,-1,'hn'),(3,0,1,'nh')]
        requests = [
            (x,y,1,1,'jxy','(br k)'), (x,z,-1,-2,'jxz',None),
            (1,2,1,1,'(a2.wl.revBlue k)','(br k)'), (0,4,-1,1,'a4.hw','k'),
            (29,30,1,1,'(a30.wl.revBlue k)','(br k)'),
            (x,45,1,-1,'(orderedJoint t45.mark)','k'),
            (z,58,1,-1,'(orderedJoint t58.mark)','k')]
    a.witnesses_on_path(requests,base)
    for i,j,d,s in facts:
        a.add('unitEq '+s,e(i,j,d))
    text += ''.join('  '+s+'\n' for s in a.steps)
    text += emit(roots,hints,a.proof)
    file = DIR.parent / ('OneWay'+src.__name__.title()+'.lean')
    file.write_text(text+'\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    for src in (negative, forced, positive):
        generate(src)
