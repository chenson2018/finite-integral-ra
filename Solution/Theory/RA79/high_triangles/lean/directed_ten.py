"""Direct ten-cycle test with one ordinary point and its four targets.

The orientation clause is sufficient because reversing both the indices
and the red sign makes it true whenever it fails. The five forbidden
conjunctions are exactly the rows used for the pentagon contradiction.
"""
import gzip
import json
from itertools import product

from late import Late, LABEL
from sampling import DIR, R, emit, header, red, blue, turns


def problem():
    side = [2,-2]*5 + [0]*10 + [2,-2]*2
    returns, witnesses, facts = [], [], []
    for i in range(10):
        j = (i+1) % 10
        h,l = (i,j) if i%2 == 0 else (j,i)
        returns.append((h,l,i+10,1 if i==h else -1))
        facts.extend([(h,i+10,2),(l,i+10,-2)])
        witnesses.extend((x,i+10,s,t) for x,s,t in product((h,l),R,R))
    for i,j in product(range(10),repeat=2):
        if i%2 != j%2:
            facts.append((i,j,{1:1,9:-1}.get((j-i)%10,side[j])))
    f,e = turns.sampling(side, returns, [], witnesses, extra=1)
    x = len(side)+len(witnesses)
    targets = [(x,20,1),(x,21,1),(x,22,-1),(x,23,-1)]
    f.extend([e(i,j,d)] for i,j,d in facts+targets)
    for i,j in product(range(24),repeat=2):
        if side[i] == 2 and side[j] == -2:
            f.extend([[-e(i,j,-2),e(j,i,2)],[-e(j,i,2),e(i,j,-2)]])
    f.append([-e(0,8,1),e(0,2,-1)])

    def high(i):
        return (2*i)%10

    def lower(i):
        return 10 + high(i)

    def upper(i):
        return 10 + high(i) - 1 if high(i) else 19

    types = [[(high(i+1),-1),(high(i+2),1),(lower(i),2),(upper(i),2),
              (lower(i+1),-2),(upper(i+2),-2)] for i in range(5)]
    for pattern in types:
        f.append([-e(x,j,s) for j,s in pattern])
    return f, side, returns, witnesses, facts, targets, types


def build():
    f,side,returns,witnesses,facts,targets,types = problem()
    with gzip.open(DIR / 'lean/directed_ten.json.gz') as z:
        indices,hints = json.load(z)
    a = Late(side,returns,[],[],False,81)
    e = a.e
    h = header.replace('Two successive one-way crossings','Ordinary labels on a directed ten-cycle')
    h = h.replace('lean/sampling.py','lean/directed_ten.py')
    h = h.replace('RA79.ClauseRules','RA79.DirectedTenRules')
    h += """theorem DirectedPattern.tenTypes {X : Type*} {M : code.Rep X} {b d : ℕ}
    (sep : JointSeparation M b) (k : Blue b) (r : Red d)
    {p : Fin 10 → Ultrafilter X} (pat : DirectedPattern M b d 10 true p)
    (orient : first M (p 0) (p 8) = d → first M (p 0) (p 2) = 3 - d) :
    PentagonLabels M b d := by
  classical
"""
    for i in range(10):
        a.steps += [f'let p{i} := p {i}',
                    f'have h{i} : AtEnd M {LABEL[side[i]]} p{i} := pat.ends {i}']
    for i,j,s in facts:
        if j < 10:
            a.steps += [f'have e{i}_{j} : first M p{i} p{j} = {LABEL[s]} := pat.labels {i} {j} (by decide)']
        a.add(f'unitEq e{i}_{j}',e(i,j,s))
    for i,j,w,s in returns:
        a.steps += [f'obtain ⟨p{w},a{w},e{i}_{w},e{j}_{w}⟩ := DirectedPattern.edge sep k {red(s)} h{i} h{j} e{i}_{j}']
    a.steps += ['let H : Fin 5 → Ultrafilter X := ![p0,p2,p4,p6,p8]',
                'let S : Fin 5 → Ultrafilter X := ![p10,p12,p14,p16,p18]',
                'let T : Fin 5 → Ultrafilter X := ![p19,p11,p13,p15,p17]',
                'refine ⟨H,S,T,?_⟩','intro x','by_contra no','let p104 : Ultrafilter X := pure x']
    for i,pattern in enumerate(types):
        ty = ' → '.join(f'first M p104 p{j} = {LABEL[s]}' for j,s in pattern)
        a.steps += [f'have deny{i} : {ty} → False :=',
                    f'  fun a c v u l t ↦ no ⟨{i},a,c,v,u,l,t⟩']
        a.add(f'deny{i}',*(-e(104,j,s) for j,s in pattern))
    for i,j,s in targets:
        a.steps += [f'obtain ⟨p{j},h{j},t{j}⟩ := DirectedPattern.target M x {blue(side[j])} {red(s)}']
        a.add(f'unitEq t{j}', e(i,j,s))
    for i,j in product(a.probes,repeat=2):
        if side[i] == 2 and side[j] == -2:
            a.add(f'DirectedPattern.implies (DirectedPattern.miss sep k h{i} h{j})',-e(i,j,-2),e(j,i,2))
            a.add(f'DirectedPattern.implies (DirectedPattern.backMiss sep k h{i} h{j})',-e(j,i,2),e(i,j,-2))
    a.add('DirectedPattern.implies orient',-e(0,8,1),e(0,2,-1))
    a.make()
    for z,(i,w,s,t) in enumerate(witnesses,len(side)):
        if side[i] == 2:
            a.witness(z,i,w,s,t,f'a{w}.hw','k')
        else:
            a.witness(z,i,w,s,t,f'(a{w}.wl.revBlue k)','(br k)')
    out = h + ''.join('  '+s+'\n' for s in a.steps)
    out += emit([f[i] for i in indices],hints,a.proof)
    (DIR.parent / 'DirectedTenTypes.lean').write_text(out + '\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    build()
