"""Reconstruct both finite tests in parallel/separated.md with Lean proofs."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
import json

from sampling import DIR, R, emit, header, info
from late import Late


def source():
    # The checker and this generator have the same basename.
    spec = spec_from_file_location('parallel_separated', DIR / 'parallel/separated.py')
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def late_target(a):
    # Keep the actual high target of y from the P column.  Only the
    # initial thirteen labels of this target and the two points are copied.
    a.steps.remove('have f13 := h13.escapes k')
    a.prefix(13)
    a.steps.extend([
        'have g := genericRow M p2 F13',
        'obtain ⟨_,y,w,_,⟨p13,_,t13⟩,tw,_,_,wy⟩ := u.path.sample',
        '  (Eventually.of_forall fun _ ↦ trivial) (v7.retain F13) g',
        'let p18 : Ultrafilter X := pure y',
        'let p19 : Ultrafilter X := pure w',
        'have h13 := t13.backTarget k',
        'have f13 := h13.escapes k',
        'have jwy := orderedJoint ((firstPurePure M w y).trans wy)',
    ])
    a.add('unitEq t13.sign',a.e(18,13,1))
    a.inherit(13,7,13,'t13.oldU')
    a.inherit(18,1,13,'t13.oldP')
    a.inherit(19,2,13,'tw')
    a.joint(19,18,2,'jwy')
    for z,(s,t) in enumerate(product(R,R),20):
        a.witness(z,18,19,s,t,'(jwy.revBlue k)')


def generate(case):
    formula, data = info(source(), case)
    hints = json.loads((DIR/'parallel/separated.json').read_text())[case]
    a = Late(**data)
    e = a.e
    text = header.replace('Two successive one-way crossings',
                          'Signs at a failed return' if not case else 'A hit at a failed return')
    text = text.replace('lean/sampling.py','lean/separated.py')
    text = text.replace('public import Solution.Theory.RA79.ClauseRules',
        'public import Solution.Theory.RA79.OrderedRetained\npublic import Solution.Theory.RA79.CrossSeparation')
    name = 'returnHit' if case else 'returnSigns'
    cols = 'p0 p1 p2 p3 p4' + (' p9' if case else '')
    text += f"""theorem CompanionReturn.{name} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{{cols} : Ultrafilter X}} (k : Blue b) (r : Red d)
    (u : CompanionReturn M p0 p1 p2 p3 p4 b d)"""
    if case:
        text += """
    (wh : first M p2 p0 = 3 - d) (wv : first M p2 p4 = d)
    (h9 : AtEnd M b p9) (gh : first M p9 p0 = d) :
    Red (first M p0 p9) := by
  apply (h9.colour p0).resolve_right
  intro hg
"""
    else:
        text += """ :
    first M p2 p0 = 3 - d ∧ first M p2 p4 = d := by
  classical
  by_contra denied
  have fail : first M p2 p0 = 3 - d → first M p2 p4 = d → False :=
    fun wh wv ↦ denied ⟨wh,wv⟩
"""
    text += """  have h0 := u.sides.hi
  have h1 := u.sides.lo
  have h3 := u.sep.lo
  have noSep (Q : Ultrafilter X) (f : Escapes Q) :
      first M p0 Q = b → first M p1 Q = 7 - b → False :=
    fun h l ↦ u.failure ⟨Q,h0,h1,f,h,l⟩
  have a2 : Arch M p0 p1 p2 b d :=
    ⟨h0,h1,orderedJoint u.forward,u.sides.hw,u.sides.wl⟩
  have c3 := (conditionalOfSeparator k (rr r) h3 u.hn u.sep.left u.sep.right).mixed
  have a4 := c3.arch h0
  obtain ⟨p5,p6,c5⟩ := mixed (M := M) p3 (br k) (rr r)
  have a6 := c5.backArch k (rr r) h3
  have h5 := a6.hi
  obtain ⟨p7,p8,v7⟩ := conditional (M := M) p1 (br k) r
  have c7 := v7.mixed
  have a8 := c7.backArch k r h1
  have h7 := a8.hi
"""
    a.make(skip=3)
    facts = [(0,1,1,'u.forward'), (1,0,-1,'u.backward'), (0,2,-1,'u.mark'),
             (1,2,-2,'u.other'), (0,3,-1,'u.hn'), (1,3,1,'u.ln'), (3,1,-1,'u.nl'),
             (0,4,2,'u.sep.left'), (3,4,-2,'u.sep.right'), (3,0,1,'u.nh')]
    for i in a.probes:
        a.add(f'noSep p{i} f{i}',-e(0,i,2),-e(1,i,-2))
    if case:
        facts += [(2,0,-1,'wh'),(2,4,1,'wv'),(9,0,1,'gh'),(0,9,2,'hg')]
    else:
        a.add('fail',-e(2,0,-1),-e(2,4,1))
        late_target(a)
    for i,j,d,value in facts:
        a.add('unitEq '+value,e(i,j,d))
    text += ''.join('  '+s+'\n' for s in a.steps)
    text += emit(formula,hints,a.proof)
    file = DIR.parent / f'ReturnConflict{case}.lean'
    file.write_text(text+'\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    for case in (0,1):
        generate(case)
