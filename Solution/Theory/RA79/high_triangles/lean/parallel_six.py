"""Reconstruct the seven-pair obstruction from parallel/six.py in Lean."""
from itertools import combinations, product
import gzip
import json

from sampling import DIR, R, Sampling, emit, header, red
import six


def record(a, i, flags, x, y, prefix, column=14):
    """A partially applied tag lemma takes the labels in the checker's order."""
    h, l = 2*i, 2*i+1
    signs = ([(h,column,-2),(h,0,x)] if flags & 1 else [(h,column,x)])
    signs += ([(l,column,2),(l,1,y)] if flags & 2 else [(l,column,y)])
    lemma = {
        1: f'tag1 k (E 0) (E {i}) {red(y)}',
        2: f'tag2 k (E 0) (E {i}) {red(x)}',
        3: f'tag3 (E 0) (E {i})',
    }[flags]
    binders = []
    for j,(p,q,d) in enumerate(signs):
        label = {1: '1', -1: '2', 2: 'b', -2: '7 - b'}[d]
        binders.append(f'({prefix}{j} : first M p{p} p{q} = {label})')
        lemma += f' {prefix}{j}'
    return binders, '(' + lemma + ')', [-a.e(*s) for s in signs]


def generate():
    with gzip.open(DIR / 'parallel/six.json.gz') as f:
        hints = json.load(f)
    formula = six.problem()
    a = Sampling([2,-2]*7+[0]*7, [], [], [], False, 0)
    e = a.e
    a.domains()
    text = header.replace('Two successive one-way crossings', 'Excluding seven pairs in record order')
    text = text.replace('lean/sampling.py', 'lean/parallel_six.py')
    text = text.replace('RA79.ClauseRules', 'RA79.ParallelSixRules')
    text = text.replace('open Filter Deletion Rules', 'open Filter Deletion Rules ParallelSix')
    text += """theorem ParallelSix.conflict {X : Type*} {M : code.Rep X} {b : ℕ}
    (k : Blue b) (E : Fin 7 → Edge M b) (apart : ∀ i j, i ≠ j → Apart (E i) (E j))
    (sorted : ∀ i j, 0 < i → i < j → key (E 0) (E i) < key (E 0) (E j)) : False := by
  have r : Red 1 := Or.inl rfl
"""
    for i in range(7):
        h, l, w = 2*i, 2*i+1, 14+i
        text += f"""  let p{h} := (E {i}).H
  let p{l} := (E {i}).L
  let p{w} := (E {i}).W
  have h{h} := (E {i}).sep.hi
  have h{l} := (E {i}).sep.lo
  have f{h} := h{h}.escapes k
  have f{l} := h{l}.escapes (br k)
  have f{w} := (E {i}).sep.free
"""
        a.add(f'unitEq (E {i}).sep.left', e(h,w,2))
        a.add(f'unitEq (E {i}).sep.right', e(l,w,-2))
        for j in range(7):
            if i == j:
                continue
            p,q = 2*j,2*j+1
            sep = f'(apart {j} {i} (by decide))'
            a.add(f'{sep}.marks k', e(p,w,-2), e(q,w,2))
            a.add(f'noHighBlue k (E {j}) (E {i})', -e(p,w,-2),-e(p,h,2))
            a.add(f'noLowBlue k (E {j}) (E {i})', -e(q,w,2),-e(q,l,-2))
            a.add(f'{sep}.high k', -e(p,w,2))
            a.add(f'{sep}.low k', -e(q,w,-2))
    for i,j in combinations(range(1,7),2):
        text += f'  have ord{i}{j} := sorted {i} {j} (by decide) (by decide)\n'
        for left,right in product(product((1,2,3),R,R), repeat=2):
            if left < right:
                continue
            bs, s, u = record(a,i,*left,'x')
            bt, t, v = record(a,j,*right,'y')
            inputs = ' '.join(bs+bt)
            a.add(f'(fun {inputs} ↦ wrongOrder ord{i}{j} {s} {t} (by decide))', *u, *v)
    text += emit(formula, hints, a.proof)
    (DIR.parent / 'ParallelSixConflict.lean').write_text(
        text + '\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    generate()
