"""Reconstruct hidden/exclude.py with three successive ordinary samples."""
from itertools import product
import json
import sys

from late import DIR, LABEL, Late, bad, forbidden, red, emit, header

sys.path.insert(0, str(DIR / 'rectangle' / 'hidden'))
import exclude


START = """theorem hiddenExclude {X : Type*} {M : code.Rep X} (mismatch : MismatchRule M)
    {b d : ℕ} {p0 p1 p2 p3 p5 p4 p6 : Ultrafilter X}
    (k : Blue b) (r : Red d) (hidden : HiddenPair M p0 p1 p2 b d)
    (left : Separates M p0 p3 p4 b) (right : Separates M p5 p1 p6 b)
    (ha : first M p0 p3 = d) (ah : first M p3 p0 = d)
    (bl : first M p5 p1 = 3 - d) (lb : first M p1 p5 = 3 - d)
    (wh : first M p2 p0 = d) (wl : first M p2 p1 = 3 - d)
    (ls : first M p1 p4 = 3 - d) : False := by
  classical
  have h0 := hidden.hi
  have h1 := hidden.lo
  have h3 := left.lo
  have h5 := right.hi
  have a2 := hidden.arch
  have a4 := left.arch k
  have a6 := right.arch k
  rw [ha] at a4
  rw [bl] at a6
  obtain ⟨p7,p8,v7⟩ := conditional (M := M) p0 k (rr r)
  obtain ⟨p9,p10,v9⟩ := conditional (M := M) p1 (br k) r
  obtain ⟨p11,p12,v11⟩ := conditional (M := M) p3 (br k) (rr r)
  have c7 := v7.mixed
  have c9 := v9.mixed
  have c11 := v11.mixed
  have a8 := c7.arch h0
  have a10 := c9.backArch k r h1
  have a12 := c11.backArch k (rr r) h3
  have h7 := c7.lo
  have h9 := a10.hi
  have h11 := a12.hi
  have m7 := mismatch k (rr r) h0 v7
  have m9 := mismatch (br k) r h1 v9
  have m11 := mismatch (br k) (rr r) h3 v11
  rw [rd r] at m7 m11
"""


def late_pair(a, i, j, p, name):
    # The ordered label between two fixed points is the label to the
    # later point's source. It occupies a column of the original array.
    for k, (s,t,u) in product(a.probes, bad):
        a.add(f'Rules.forbid {forbidden(s,t,u)} (HiddenRules.lateTriangle {name} p{k})',
              -a.e(i,p,s), -a.e(j,k,t), -a.e(i,k,u))


def later_witness(a, z, i, s, t, name):
    assert t == -s
    a.steps += [f'obtain ⟨p{z},q{z}⟩ := HiddenRules.guarded k {red(s)} f5 {name}']
    if s == -1:
        a.steps += [f'rw [rd r] at q{z}']
    for row, d, leg in [(i,s,1), (25,t,2)]:
        for k, (x,y,u) in product(a.probes, bad):
            if x != d:
                continue
            a.add(f'fun g : first M p{i} p5 ≠ {LABEL[s]} ↦ '
                  f'Rules.left {forbidden(x,y,u)} (q{z} g p{k}).{leg}',
                  a.e(i,5,s), -a.e(z,k,y), -a.e(row,k,u))


def build():
    witnesses, indices, hints = json.loads((DIR / 'rectangle/hidden/exclude.json').read_text())
    formula = exclude.problem(witnesses)
    assert len(witnesses) == 6
    side = [2,-2,0,-2,0,2,0,-2,0,2,0,2,0,-2,0,2,0]
    returns = [(0,1,2,1),(0,3,4,1),(5,1,6,-1),(0,7,8,-1),(9,1,10,-1),(11,3,12,1)]
    children = [(0,7,-1),(1,9,1),(3,11,-1)]
    a = Late(side,returns,children,[],False,9)
    a.start(13)
    e = a.e
    for i,j,d,u in [(0,1,-2,'hidden.forward'),(1,0,2,'hidden.backward'),
                    (0,3,1,'ha'),(3,0,1,'ah'),(0,4,2,'left.left'),(3,4,-2,'left.right'),
                    (1,5,-1,'lb'),(5,1,-1,'bl'),(1,6,-2,'right.right'),(5,6,2,'right.left'),
                    (2,0,1,'wh'),(2,1,-1,'wl'),(1,4,-1,'ls')]:
        a.add(f'unitEq {u}', e(i,j,d))
    for i,j,d in children:
        k = 'k' if side[i] == 2 else '(br k)'
        a.add(f'fun eq ↦ rb (m{j} eq) {k}', -e(i,j,-d), -e(j,i,side[i]))
    a.steps += ['obtain ⟨x,p13,p14,t13⟩ := (v7.retain F13).exists',
                'let p23 : Ultrafilter X := pure x']
    a.copy(23,0,7,13,13,-1)
    a.steps += ['have f13 := h13.escapes (br k)', 'have w14 := t13.window k']
    a.marks(14)
    a.prefix(15)
    a.steps += ['obtain ⟨y,⟨p15,p16,t15⟩,xy⟩ := ((v9.retain F15).and (HiddenRules.incoming M p1 x)).exists',
                'let p24 : Ultrafilter X := pure y']
    a.copy(24,1,9,15,15,1)
    a.steps += ['have f15 := h15.escapes k', 'have w16 := t15.backWindow k']
    a.joint(16,15,-2,'t15.side')
    a.marks(16)
    a.prefix(17)
    a.steps += ['obtain ⟨z,row,xz,yz⟩ := ((HiddenRules.lateRow M p5 F17).and',
                '  ((HiddenRules.incoming M p5 x).and (HiddenRules.incoming M p5 y))).exists',
                'let p25 : Ultrafilter X := pure z']
    a.inherit(25,5,17,'row')
    for i,j,p,name in [(23,24,1,'xy'),(23,25,5,'xz'),(24,25,5,'yz')]:
        late_pair(a,i,j,p,name)
    for z,(i,j,s,t) in enumerate(witnesses[:4],17):
        a.witness(z,i,j,s,t,a.legs[i,j],'k')
    for z,(i,j,s,t) in enumerate(witnesses[4:],21):
        assert j == -6 and i in (-1,-2)
        later_witness(a,z,22-i,s,t,'xz' if i == -1 else 'yz')
    h = header.replace('Two successive one-way crossings','Exclusion of a hidden pair')
    h = h.replace('lean/sampling.py','lean/hidden_exclude.py')
    h = h.replace('RA79.ClauseRules','RA79.HiddenExcludeRules')
    out = h + START + ''.join('  '+s+'\n' for s in a.steps)
    out += emit([formula[i] for i in indices], hints, a.proof)
    (DIR.parent / 'HiddenExclude.lean').write_text(out + '\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    build()
