"""Generate Lean proofs using the sampling rules of parallel/turns.py."""
from itertools import product, combinations, permutations
from pathlib import Path
import gzip
import json
import sys

DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(DIR / 'parallel'))
import turns
from turns import A, R, bad
from compile_rup import emit


def info(source, case):
    record = {}
    old = source.sampling
    def save(side, returns, children, witnesses, overlap=False, extra=0):
        record.update(side=side, returns=returns, children=children,
                      witnesses=witnesses, overlap=overlap, extra=extra)
        return old(side, returns, children, witnesses, overlap, extra)
    source.sampling = save
    try:
        formula = source.problem(case)
    finally:
        source.sampling = old
    return formula, record


def red(s):
    return 'r' if s == 1 else '(rr r)'


def blue(b):
    return 'k' if b == 2 else '(br k)'


def forbidden(a,b,c):
    i = bad.index((a,b,c))
    return f"(bad{i} {'r' if i < 6 else 'k'})"


class Sampling:
    def __init__(self, side, returns, children, witnesses, overlap, extra):
        self.side = side
        self.probes = range(len(side))
        self.rows = range(len(side)+extra+len(witnesses))
        self.steps = []
        self.proofs = {}
        self.legs = {}
        self.returns = returns
        self.children = children
        self.witnesses = witnesses
        self.overlap = overlap

    def e(self,i,j,a):
        return 1 + 4 * (i * len(self.side) + j) + A.index(a)

    def add(self, term, *lits):
        self.proofs[tuple(lits)] = term

    def domains(self):
        e = self.e
        neq = ['neqR r','rb r k','rb r (br k)','rb (rr r) k','rb (rr r) (br k)','neqB k']
        for i, j in product(self.rows, self.probes):
            self.add(f'cases4 k r M p{i} f{j}', *(e(i,j,d) for d in A))
            for (a,b),t in zip(combinations(A,2),neq):
                self.add(f'Rules.unique (first M p{i} p{j}) ({t})',-e(i,j,a),-e(i,j,b))
            if self.side[j]:
                t = 'endMark' if self.side[j] == 2 else 'endBack'
                self.add(f'{t} k p{i} h{j}',-e(i,j,-self.side[j]))
            if i == j:
                self.add(f'Rules.diagonal k M f{j}',e(i,j,2),e(i,j,-2))

    def joint(self,i,j,s,name):
        e = self.e
        self.legs[i,j] = name
        for a,b,c in bad:
            n = forbidden(a,b,c)
            if a == s:
                for k in self.probes:
                    self.add(f'Rules.left {n} ({name}.after p{k})',-e(j,k,b),-e(i,k,c))
            if b == s and i in self.probes and j in self.probes:
                for k in self.rows:
                    self.add(f'Rules.mid {n} ({name}.before p{k})',-e(k,i,a),-e(k,j,c))

    def marks(self,w):
        e = self.e
        for i,j,s in product(self.rows,self.probes,R):
            if self.side[j]:
                t = 'markUp' if self.side[j] == 2 else 'markDown'
                self.add(f'{t} k {red(s)} p{i} w{w} h{j}',-e(i,w,s),-e(i,j,s),e(j,w,-self.side[j]))
        for i,j,s in self.children:
            t = 'childUp' if self.side[j] == -2 else 'childDown k'
            self.add(f'{t} w{w} c{j}',-e(i,w,s),e(j,w,-self.side[j]))

    def make(self, skip=0):
        e = self.e
        self.domains()
        for i,j,s in self.children[skip:]:
            w = j+1
            self.steps.append(f'obtain ⟨p{j},p{w},c{j}⟩ := mixed (M := M) p{i} {blue(self.side[i])} {red(s)}')
            if self.side[i] == 2:
                self.steps.extend([f'have h{j} := c{j}.lo',f'have a{w} := c{j}.arch h{i}'])
            else:
                self.steps.extend([f'have a{w} := c{j}.backArch k {red(s)} h{i}',f'have h{j} := a{w}.hi'])
        for j,s in enumerate(self.side):
            if s:
                self.steps.append(f'have f{j} := h{j}.escapes {blue(s)}')
        for h,l,w,d in self.returns:
            self.steps += [f'have f{w} := a{w}.free k',f'have w{w} := a{w}.window k']
            for i,j,s,t in [(h,l,d,'hl'),(h,w,2,'hw'),(w,l,2,'wl')]:
                # A child of a low probe yields the double reverse of its sign.
                name = f'a{w}.{t}'
                if t == 'hl' and (l,h,-1) in self.children:
                    self.steps += [f'have j{w} := {name}',f'rw [rd r] at j{w}']
                    name = f'j{w}'
                self.joint(i,j,s,name)
            self.marks(w)
            if self.overlap:
                for (a,b,c),p in zip(permutations((h,l,w)),
                    ('','.swap.rotate','.swap','.rotate','.rotate.rotate','.rotate.swap')):
                    # All six permutations of the three covering columns.
                    for i,j,s in product(self.probes,self.probes,R):
                        t = "over r" if s == 1 else "overBack r"
                        self.add(f'{t} ((a{w}.cover k){p}) p{i} p{j}',-e(i,a,s),-e(i,c,-s),
                                 -e(j,b,-s),-e(j,c,s),e(i,j,s))
        for z,(i,j,a,b) in enumerate(self.witnesses,len(self.side)):
            self.steps.append(f'obtain ⟨p{z},q{z}⟩ := {self.legs[i,j]}.redWitnessRow k {red(a)} {red(b)}')
            for x,d,leg in [(i,a,1),(j,b,2)]:
                for s,t,u in bad:
                    if s == d:
                        for k in self.probes:
                            self.add(f'leftRev {forbidden(s,t,u)} (q{z} p{k}).{leg}',-e(x,k,u),-e(z,k,t))

    def proof(self,index,lits):
        if lits in self.proofs:
            return self.proofs[lits]
        if len(lits) == 3 and all(x<0 for x in lits):
            (i,j,a),(jj,k,b),(ii,kk,c) = [self.decode(x) for x in lits]
            if (i,j,k) == (ii,jj,kk) and (a,b,c) in bad:
                return f'Rules.forbid {forbidden(a,b,c)} (triangle M p{i} p{j} p{k})'
        raise KeyError((index,lits,[self.decode(x) for x in lits]))

    def decode(self,x):
        z,a = divmod(abs(x)-1,4)
        return (*divmod(z,len(self.side)),A[a])


header = """/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ClauseRules
meta import Solution.Theory.RA79.ClauseProof

/-!
# Two successive one-way crossings

Generated by `high_triangles/lean/sampling.py`. The last tactic reconstructs
a proof from the displayed premises by reverse unit propagation.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion Rules

set_option linter.style.longLine false in
set_option maxHeartbeats 0 in
-- The certificate contains thousands of small clause applications.
set_option maxRecDepth 100000 in
"""


def turn(case):
    formula,data = info(turns,case)
    with gzip.open(DIR/'parallel/turns.json.gz') as f:
        hints = json.load(f)[case]
    a = Sampling(**data)
    sign = 'd' if case == 2 else '3 - d'
    hs = [
        '(noB : ∀ Q, AtEnd M (7 - b) Q → first M p0 Q ≠ 7 - b → first M Q p0 = d → False)',
        '(noB : ∀ Q, AtEnd M (7 - b) Q → first M p0 Q = d → first M Q p0 = d → False)',
        '(noA : ∀ Q, AtEnd M b Q → first M p2 Q = 3 - d → first M Q p2 = d → False)'
    ][case]
    if case:
        hs += '\n    (noC : ∀ Q, AtEnd M b Q → first M p1 Q ≠ b → first M Q p1 ≠ 7 - b → False)'
    s = header + f"""theorem turnConflict{case} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    (k : Blue b) (r : Red d) {{p0 p1 p2 : Ultrafilter X}}
    (h0 : AtEnd M b p0) (h1 : AtEnd M (7 - b) p1) (h2 : AtEnd M (7 - b) p2)
    (u0 : first M p0 p1 = d) (u1 : first M p2 p0 = {sign})
    (u2 : first M p0 p2 = 7 - b) (u3 : first M p1 p0 = b)
    {hs} : False := by
  obtain ⟨p3,a3⟩ := (orderedJoint u0).arch k r h0 h1
"""
    if case == 2:
        s += "  obtain ⟨p4,a4⟩ := ((orderedJoint u1).revRed r).arch k (rr r) h0 h2\n"
    else:
        s += """  have j4 := (orderedJoint u1).revRed (rr r)
  rw [rd r] at j4
  obtain ⟨p4,a4⟩ := j4.arch k r h0 h2
"""
    a.make()
    e = a.e
    for i,l in enumerate([(0,1,1),(2,0,1 if case==2 else -1),(0,2,-2),(1,0,2)]):
        a.add(f'unitEq u{i}',e(*l))
    for i,b in enumerate(a.side):
        if b == -2 and case == 0:
            a.add(f'noB p{i} h{i}',e(0,i,-2),-e(i,0,1))
        if b == -2 and case == 1:
            a.add(f'noB p{i} h{i}',-e(0,i,1),-e(i,0,1))
        if b == 2 and case:
            a.add(f'noC p{i} h{i}',e(1,i,2),e(i,1,-2))
        if b == 2 and case == 2:
            a.add(f'noA p{i} h{i}',-e(2,i,-1),-e(i,2,1))
    s += ''.join('  '+t+'\n' for t in a.steps)
    s += emit(formula,hints,a.proof)
    (DIR.parent/f'TurnConflict{case}.lean').write_text(s+'\nend RACatalog.S0N2.RA79.PairSamples\n')



def incoming_zero():
    import incoming
    formula,data = info(incoming,0)
    with gzip.open(DIR/'parallel/incoming.json.gz') as f:
        hints = json.load(f)[0]
    a = Sampling(**data)
    s = header.replace('Two successive one-way crossings', 'A crossing into an unpaired probe') + """theorem incomingConflict {X : Type*} {M : code.Rep X} {b d : ℕ}
    (k : Blue b) (r : Red d) {p0 p1 p2 p4 : Ultrafilter X}
    (h0 : AtEnd M b p0) (h2 : AtEnd M (7 - b) p2)
    (c1 : Mixed M p0 p1 p4 b (3 - d))
    (u0 : first M p0 p2 = d) (u1 : first M p0 p1 = 7 - b)
    (noC : ∀ Q, AtEnd M b Q → first M Q p2 ≠ 7 - b → first M p2 Q ≠ b → False)
    (noD : ∀ Q, AtEnd M b Q → first M p2 Q = 3 - d → False)
    (noA : ∀ Q, AtEnd M (7 - b) Q → first M Q p0 = b) : False := by
  obtain ⟨p3,a3⟩ := (orderedJoint u0).arch k r h0 h2
  have a4 := c1.arch h0
  have h1 := c1.lo
"""
    a.make(skip=1)
    e = a.e
    a.add('unitEq u0',e(0,2,1))
    a.add('unitEq u1',e(0,1,-2))
    for i,b in enumerate(a.side):
        if b == 2:
            a.add(f'noC p{i} h{i}',e(i,2,-2),e(2,i,2))
            a.add(f'noD p{i} h{i}',-e(2,i,-1))
        if b == -2:
            a.add(f'unitEq (noA p{i} h{i})',e(i,0,2))
    s += ''.join('  '+t+'\n' for t in a.steps)
    s += emit(formula,hints,a.proof)
    (DIR.parent/'IncomingConflict.lean').write_text(s+'\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    for case in range(3):
        turn(case)
    incoming_zero()
