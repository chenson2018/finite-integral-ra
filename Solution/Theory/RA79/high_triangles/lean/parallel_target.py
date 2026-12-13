"""Generate the parallel target implication used in parallel/next.md."""
from importlib.util import module_from_spec, spec_from_file_location
import json

from sampling import DIR, emit, header, bad
from late import Late


def generate():
    spec = spec_from_file_location('target', DIR / 'rectangle/parallel_target.py')
    source = module_from_spec(spec)
    spec.loader.exec_module(source)
    formula = source.problem()
    indices, hints = json.loads((DIR / 'rectangle/parallel_target.json').read_text())

    side = [2,-2,0,-2,2,0,2,0,2,0,-2,0,-2,0,-2]
    returns = [(0,1,2,1),(4,1,5,-1),(6,1,7,1),(8,3,9,1),(6,10,11,1),(8,12,13,1)]
    children = [(1,4,1),(1,6,-1),(3,8,-1),(6,10,1),(8,12,1)]
    a = Late(side,returns,children,[],False,3)
    e = a.e
    text = header.replace('Two successive one-way crossings','Parallel conditional companion and an ordered target')
    text = text.replace('lean/sampling.py','lean/parallel_target.py')
    text = text.replace('public import Solution.Theory.RA79.ClauseRules',
        'public import Solution.Theory.RA79.OrderedRetained\npublic import Solution.Theory.RA79.CrossSeparation')
    text += """theorem BlueSides.parallelTarget {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p2 p3 V : Ultrafilter X} (k : Blue b) (r : Red d)
    (u : BlueSides M p0 p1 p2 b) (hq : first M p0 p1 = d)
    (v : Conditional M p0 p3 V b (3 - d))
    (hl : first M p0 p3 = d) (lh : first M p3 p0 = d) :
    first M p0 p2 = b ∧ first M p1 p2 = 7 - b := by
  classical
  by_contra denied
  have fail : first M p1 p2 = 7 - b → first M p0 p2 = b → False :=
    fun qw hw ↦ denied ⟨hw,qw⟩
  have h0 := u.hi
  have h1 := u.lo
  have h3 := v.mixed.lo
  have a2 : Arch M p0 p1 p2 b d := ⟨h0,h1,orderedJoint hq,u.hw,u.wl⟩
"""
    a.make()
    a.steps.remove('have f14 := h14.escapes (br k)')
    for i,j,s in children:
        a.joint(i,j,s,f'c{j}.hl')
    a.add('unitEq hq',e(0,1,1))
    a.add('unitEq hl',e(0,3,1))
    a.add('unitEq lh',e(3,0,1))
    a.add('fail',-e(1,2,-2),-e(0,2,2))
    a.prefix(14)
    a.steps.extend([
        'have g := genericRow M p2 F14',
        'have hx := v.retain F14',
        'obtain ⟨D,l0,l2,c⟩ := u.hw',
        'rw [← l0] at hx',
        'rw [← l2] at g',
        'obtain ⟨⟨x,w⟩,⟨p14,_,t14⟩,tw,xw⟩ := ((pull hx).and ((pull g).and c)).exists',
        'rw [l0] at t14',
        'rw [l2] at tw',
        'let p15 : Ultrafilter X := pure x',
        'have h14 := t14.target',
        'have f14 := h14.escapes (br k)',
        'have jxw := orderedJoint ((firstPurePure M x w).trans xw)',
        'have jxl := orderedJoint ((t14.oldP p3 m14_3).trans hl)',
    ])
    a.add('unitEq t14.sign',e(15,14,-1))
    a.inherit(14,3,14,'t14.oldU')
    a.inherit(15,0,14,'t14.oldP')
    a.witness(16,15,2,-1,-1,'jxw','k')
    a.steps += [
        'have q16w (T : Ultrafilter X) (h : T ∈ F14) :',
        '    code.cyc (3 - d) (first M p16 T) (first M p2 T) = true := by',
        '  rw [← tw T h]',
        '  exact (q16 T).2',
    ]
    # The sampled w only agrees with column 2 on the first fourteen
    # columns.  No triangle with row 2 uses column 14 at this witness.
    for s,t,u in bad:
        if s == -1:
            for j in a.probes:
                lits = (-e(16,j,t),-e(2,j,u))
                term = a.proofs.pop(lits)
                if j < 14:
                    a.add(term.replace(f'(q16 p{j}).2',
                        f'(q16w p{j} m14_{j})'),*lits)
    a.witness(17,15,3,-1,1,'jxl',None)
    text += ''.join('  '+s+'\n' for s in a.steps)
    text += emit([formula[i] for i in indices],hints,a.proof)
    file = DIR.parent / 'ParallelTarget.lean'
    file.write_text(text+'\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    generate()
