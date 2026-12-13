"""Kernel proofs for the graph tests in parallel/local.py and parallel/paths.py and nosquare.py."""
import gzip
import json
from itertools import combinations

from sampling import A, DIR, emit, header, info, red, blue
from late import Late
import local, paths
from traces import Selection


def intro(title, module):
    h = header.replace('Two successive one-way crossings',title)
    h = h.replace('lean/sampling.py','lean/path_proofs.py')
    return h.replace('public import Solution.Theory.RA79.ClauseRules',
        'public import Solution.Theory.RA79.'+module)


def finish(name, text, a, roots, hints):
    text += ''.join('  '+s+'\n' for s in a.steps)
    text += emit(roots,hints,a.proof)
    (DIR.parent/(name+'.lean')).write_text(text+'\nend RACatalog.S0N2.RA79.PairSamples\n')


def local_conflict():
    formula,data = info_noarg(local)
    hints = json.loads((DIR/'parallel/local.json').read_text())
    a = Late(**data)
    e = a.e
    text = intro('A return on a pair with two joint signs','CheckedReciprocity') + """theorem BlueSides.localConflict {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p2 : Ultrafilter X} (k : Blue b) (r : Red d) (u : BlueSides M p0 p1 p2 b)
    (hl : first M p0 p1 = d) (lh : first M p1 p0 = 3 - d)
    (hw : first M p0 p2 = 3 - d) (lw : first M p1 p2 = 7 - b)
    (j : Joint M p0 p1 (3 - d)) : False := by
  classical
  have h0 := u.hi
  have h1 := u.lo
  have a2 : Arch M p0 p1 p2 b d := ⟨h0,h1,orderedJoint hl,u.hw,u.wl⟩
  obtain ⟨p3,p4,v3⟩ := conditional (M := M) p0 k (rr r)
  have c3 := v3.mixed
  have h3 := c3.lo
  have a4 := c3.arch h0
"""
    a.make(skip=1)
    a.steps.remove('have f11 := h11.escapes (br k)')
    a.prefix(11)
    a.steps.extend([
        'have g := genericRow M p1 F11',
        'have hx := v3.retain F11',
        'have jj := j',
        'obtain ⟨D,l0,l1,c⟩ := jj',
        'rw [← l0] at hx',
        'rw [← l1] at g',
        'obtain ⟨⟨x,y⟩,⟨p11,_,t11⟩,ty,xy⟩ := ((pull hx).and ((pull g).and c)).exists',
        'rw [l0] at t11',
        'rw [l1] at ty',
        'let p16 : Ultrafilter X := pure x',
        'let p17 : Ultrafilter X := pure y',
        'have h11 := t11.target',
        'have f11 := h11.escapes (br k)',
        'have jxy := orderedJoint ((firstPurePure M x y).trans xy)',
    ])
    a.inherit(11,3,11,'t11.oldU')
    a.inherit(16,0,11,'t11.oldP')
    a.inherit(17,1,11,'ty')
    a.joint(0,1,-1,'j')
    a.joint(16,17,-1,'jxy')
    for i,j,d,value in [(0,1,1,'hl'),(1,0,-1,'lh'),(0,2,-1,'hw'),(1,2,-2,'lw'),(16,11,-1,'t11.sign')]:
        a.add('unitEq '+value,e(i,j,d))
    finish('PathLocal',text,a,formula,hints)


def info_noarg(source):
    class Wrap:
        sampling = source.sampling
        def problem(self, _):
            old = source.sampling
            source.sampling = self.sampling
            try:
                return source.problem()
            finally:
                source.sampling = old
    w = Wrap()
    w.sampling = source.sampling
    return info(w,None)


class Graph(Late):
    def add(self, term, *lits):
        if lits in self.wanted:
            super().add(term, *lits)

    def graph_clauses(self):
        e = self.e
        for i,s in enumerate(self.side):
            if s==2:
                for j,t in enumerate(self.side):
                    if t==-2:
                        self.add(f'HiddenRules.implies (missReverse k h{i} h{j})',
                                 -e(i,j,-2),e(j,i,2))
                        self.add(f'HiddenRules.implies (missReverseBack k h{i} h{j})',
                                 -e(j,i,2),e(i,j,-2))
        for i,j,d in self.children:
            w = j+1
            s,t = self.side[i],self.side[j]
            args = f'{blue(s)} {red(d)} h{i}'
            self.steps.append(f'have hit{j} := c{j}.hitAtEnd {args}')
            self.steps.append(f'have mm{j} := c{j}.mismatchMarks {args}')
            if s==-2:
                self.steps.append(f'rw [bd k] at hit{j} mm{j}')
            if d==-1:
                self.steps.append(f'rw [rd r] at mm{j}')
            self.add(f'hit{j}',-e(i,j,t))
            for a,proj in [(i,1),(j,2)]:
                self.add(f'PathTests.part{proj} mm{j}',-e(i,j,-d),e(a,w,self.side[a]))


def pattern(case, test):
    use,ix,hints = test
    selected = paths.problem(case,Selection(ix),use)
    side,returns,children,witnesses,facts = paths.setup(case)
    if case == 'leaf':
        for i,j in [(0,3),(3,0)]:
            selected.append([1 + 4 * (i * len(side) + j) + A.index(2)])
    roots = [selected.kept[i] for i in ix]
    a = Graph(side,returns,children,[],False,len(use))
    a.wanted = set(map(tuple, roots))
    e = a.e
    n = returns[0][2]
    names = {'7':'seven','8':'eight','9':'nine'}
    name = names.get(case,case)
    matrix = case in paths.MATRICES
    title = f'The {name} incidence obstruction' if matrix else f'The {case}-vertex crossing test'
    text = intro(title,'PathRules')+f'theorem PathTests.{name} {{X : Type*}} {{M : code.Rep X}} '
    text += '{b : ℕ}\n' if matrix else '{b d : ℕ}\n'
    text += '    {'+' '.join(f'p{i}' for i in range(n))+' : Ultrafilter X} (k : Blue b)'
    if not matrix:
        text += ' (r : Red d)'
    text += '\n'
    for i,s in enumerate(side[:n]):
        text += f'    (h{i} : AtEnd M {"b" if s==2 else "(7 - b)"} p{i})\n'
    incidence = {(min(h,l),max(h,l)):w for h,l,w,d in returns if not d}
    for i,j in combinations(range(n),2):
        if side[i]==side[j]:
            continue
        if (i,j) in incidence:
            text += f'    (e{i}{j} : JointRed M p{i} p{j})\n'
            h,l = (i,j) if side[i]==2 else (j,i)
            w = incidence[i,j]
            rev = '.symm' if h==j else ''
            a.steps += [f'obtain ⟨p{w},s{w}⟩ := e{i}{j}{rev}.separation k h{h} h{l}',
                        f'have a{w} := s{w}.arch k']
            a.add(f'unitEq s{w}.left',e(h,w,2))
            a.add(f'unitEq s{w}.right',e(l,w,-2))
        elif (i,j,side[j]) in facts:
            text += f'    (n{i}{j} : ¬ JointRed M p{i} p{j})\n'
            a.steps += [f'have b{i}{j} := PathTests.missing h{j} n{i}{j}',
                        f'have m{i}{j} := orderedJoint b{i}{j}']
            a.add(f'unitEq b{i}{j}',e(i,j,side[j]))
            a.legs[i,j] = f'm{i}{j}'
    if matrix:
        j = len(paths.MATRICES[case])
        a.steps[0:0] = [f'let d := first M p0 p{j}',f'have r : Red d := e0{j}.redFirst k h0 h{j}']
        a.add(f'unitEq (Eq.refl (first M p0 p{j}))',e(0,j,1))
    else:
        for i,j,d in facts:
            if abs(d)==1:
                text += f'    (sign{i}{j} : first M p{i} p{j} = {"d" if d==1 else "3 - d"})\n'
                a.add(f'unitEq sign{i}{j}',e(i,j,d))
    inc = {'height':[(0,1),(0,2)], 'pair':[(0,2),(1,3)], 'fork':[(0,2),(0,3),(1,3)]}
    for i,q in inc.get(case,()):
        text += f'    (i{i}{q} : neighbours M b p{i} ⊆ neighbours M b p{q})\n'
        for j,t in enumerate(side):
            if t==-2:
                a.add(f'PathTests.included k h{q} h{j} i{i}{q}',e(i,j,-2),-e(q,j,-2))
    if case=='leaf':
        text += '    (no : ¬ JointRed M p0 p3)\n'
        a.add('unitEq (PathTests.missing h3 no)',e(0,3,2))
        a.add('unitEq (PathTests.missing h0 (fun w ↦ no w.symm))',e(3,0,2))
    if case=='spider':
        for i,q in combinations(range(1,4),2):
            text += f'    (i{i}{q} : neighbours M b p{i} ∩ neighbours M b p{q} ⊆ neighbours M b p0)\n'
            for j,t in enumerate(side):
                if t==-2:
                    a.add(f'PathTests.fan k h0 h{i} h{q} h{j} i{i}{q}',-e(j,0,2),e(j,i,2),e(j,q,2))
    text = text.rstrip()+' : False := by\n'
    a.make()
    for z,idx in enumerate(use,len(side)):
        i,j,u,v = witnesses[idx]
        a.witness(z,i,j,u,v,a.legs[i,j],blue(side[j]) if j<n and i<n else 'k')
    a.graph_clauses()
    finish('Path'+name.title(),text,a,roots,hints)


if __name__ == '__main__':
    import sys
    with gzip.open(DIR/'parallel/paths.json.gz') as f:
        tests = json.load(f)
    paths.MATRICES.update(leaf=("1110","1100","1001","0010"),
                          extension=("11100","11000","10010","00101"))
    with gzip.open(DIR/'parallel/nosquare.json.gz') as f:
        tests['leaf'],tests['extension'] = json.load(f)
    cases = sys.argv[1:] or ['local',*tests]
    for case in cases:
        if case=='local':
            local_conflict()
        else:
            pattern(case,tests[case])
