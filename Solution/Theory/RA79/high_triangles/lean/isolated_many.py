"""Certify the four, five and six isolated-edge cases using ordered representatives.

Apply the four red witness requests at a separator and across different
cells. From the first high representative to each foreign low one, add two
mixed requests with a red leg from the high point and a blue leg from the
low one. For four cells also take mixed requests from the other high points,
and then from the witnesses at the separators to representatives on
the same side as their original endpoint. The first cell fixes the
order of all remaining cells.
"""
from itertools import product, combinations
from pathlib import Path
import gzip
import json
import sys
from types import SimpleNamespace

from sampling import DIR, header, R, red
from parallel_six import record
from cell_profile import generate_profile


def extra(n, e, o, say, add):
    m = 2*n
    for i in range(n):
        add(f'Rules.diagonal k M f{m+i}', e(m+i,m+i,2), e(m+i,m+i,-2))
        for d in R:
            add(f'applyUnit (oh {i} _ {red(d)})', o(2*i,2*i+1,d))
            add(f'applyUnit (ol {i} _ {red(d)})', o(2*i+1,2*i,d))
        for j in range(n):
            if i==j:
                continue
            p = f'(apart {i} {j} (by decide))'
            add(f'{p}.marks k',e(2*i,m+j,-2),e(2*i+1,m+j,2))
            add(f'{p}.high k',-e(2*i,m+j,2))
            add(f'{p}.low k',-e(2*i+1,m+j,-2))
            add(f'noHighBlue k (E {i}) (E {j})',-e(2*i,m+j,-2),-e(2*i,2*j,2))
            add(f'noLowBlue k (E {i}) (E {j})',-e(2*i+1,m+j,2),-e(2*i+1,2*j+1,-2))
    a = SimpleNamespace(e=e)
    for i in range(1,n-1):
        j=i+1
        say(f'have ord{i}{j} := sorted {i} {j} (by decide) (by decide)')
        for left,right in product(product((1,2,3),R,R),repeat=2):
            if left < right:
                continue
            bs,s,u = record(a,i,*left,'x',column=m)
            bt,t,v = record(a,j,*right,'y',column=m)
            inputs = ' '.join(bs+bt)
            add(f'(fun {inputs} ↦ wrongOrder ord{i}{j} {s} {t} (by decide))', *u, *v)


def find(roots, out):
    from directed_search import core
    ids=list(range(len(roots)))
    best=None
    for i in range(8):
        used,hints=core([roots[j] for j in ids])
        ids=[ids[j] for j in used]
        print(out.stem,i,len(ids),len(hints),flush=True)
        if best is None or len(ids)+len(hints)<best[0]:
            best=(len(ids)+len(hints),ids,hints)
            data=json.dumps(best[1:],separators=(',',':')).encode()
            out.write_bytes(gzip.compress(data,mtime=0))


def generate(n, search):
    m=2*n
    sides=(2,-2)*n
    edges=[(i,i+1) for i in range(0,m,2)]
    adj=[{i^1} for i in range(m)]
    comp=[{i} for i in range(m)]
    data=sides,edges,{},adj,comp
    wit=[(p,w,a,b) for w,ends in enumerate(edges,m) for p,a,b in product(ends,R,R)]
    wit.extend((p,q,a,b) for p,q in combinations(range(m),2)
               if sides[p]!=sides[q] and p//2!=q//2 for a,b in product(R,R))
    if n==4:
        for i,d in product(range(n),R):
            wit.extend((2*i,2*j+1,d,-2) for j in range(n) if j!=i)
            wit.extend((2*i,2*j+1,2,d) for j in range(n))
        for x in range(3*n,3*n+8*n):
            endpoint=wit[x-3*n][0]
            wit.extend((x,y,d,sides[y]) for y,d in product(range(m),R)
                       if sides[y]==sides[endpoint])
    else:
        wit.extend((0,q,d,-2) for q in range(3,m,2) for d in R)
    rules='IsolatedMixed' if n==4 else 'IsolatedThreeRules'
    text=(header.replace('RA79.ClauseRules','RA79.IsolatedOrder\npublic import Solution.Theory.RA79.ShortCellRules\npublic import Solution.Theory.RA79.'+rules)
          .replace('Two successive one-way crossings',f'Excluding {n} isolated cells')
          .replace('lean/sampling.py','lean/isolated_many.py')
          .replace('RA79.PairSamples\n','RA79.PairSamples.CrossingGraph.ShortCell\n')
          .replace('open Filter Deletion Rules','open Filter Deletion Rules ParallelSix'))
    text+=f"""theorem isolated{n} {{X : Type*}} [Nonempty X] {{M : code.Rep X}} {{b : ℕ}}
    (t : Blue b) (s : ∀ c : Part M b, Single c) (T : Fin {n} ≃ Cell M b) : False := by
  let d := 1
  have r : Red d := .inl rfl
  obtain ⟨V,E,a,all,h,l,apart,sorted,oh,ol⟩ := Cell.order (n := {n-1}) t s T
"""
    out=Path(__file__).with_name(f'isolated_{n}.json.gz')
    result=generate_profile(text,data,edges,[],wit,out,search,isolated=sys.modules[__name__])
    (DIR.parent/f'Isolated{n}.lean').write_text(result)


if __name__=='__main__':
    for n in [int(i) for i in sys.argv[1:] if i.isdigit()] or (4,5,6):
        generate(n,'--search' in sys.argv)
