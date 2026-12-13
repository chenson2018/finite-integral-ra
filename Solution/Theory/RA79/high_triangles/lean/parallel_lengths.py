"""Kernel proofs of the long-path obstructions in parallel/lengths.py."""
import gzip
import json
import sys

from sampling import DIR, R, bad, blue, emit, forbidden, header, red
from path_proofs import Graph
from traces import Selection
import lengths


def middle(a, witnesses):
    """Choose the two parallel paths after fixing exactly the first 59 columns."""
    base = 59
    u = len(a.side) + len(witnesses)
    v = u + 1
    # The last four conditional choices have parents among u,v's new targets.
    before = next(i for i,s in enumerate(a.steps) if s.startswith('obtain ⟨p67,'))
    later = a.steps[before:]
    a.steps = a.steps[:before]
    a.prefix(base)
    a.steps.extend([
        'obtain ⟨u,v,t⟩ := LengthRules.parallel M k r (h4.escapes k) F59',
        f'let p{u} : Ultrafilter X := pure u', f'let p{v} : Ultrafilter X := pure v',
    ])
    for i in range(base,base+8):
        sign = R[(i-base)%2]
        x, p = ('u',u) if i<base+4 else ('v',v)
        a.steps.append(f'obtain ⟨p{i},h{i},q{i}⟩ := DirectedPattern.target M {x} {blue(a.side[i])} {red(sign)}')
        a.add(f'unitEq q{i}',a.e(p,i,sign))
    a.steps += later
    for row,d,leg in [(u,-1,'firstRed'),(u,-2,'firstBlue'),(v,1,'lastRed'),(v,2,'lastBlue')]:
        for i in range(base):
            for s,b,c in bad:
                if s == d:
                    a.add(f'Rules.left {forbidden(s,b,c)} (t.{leg} p{i} m59_{i})',
                          -a.e(row,i,b),-a.e(4,i,c))
    # The auxiliary SAT variable denotes the proposition [u,v] = b.
    chord = a.e(v+1,0,1)
    for i in a.probes:
        for d,b,c in bad:
            n = forbidden(d,b,c)
            if d == 2:
                a.add(f'LengthRules.fromPositive (M := M) (U := p{u}) (V := p{v}) p{i} {n}',
                      -chord,-a.e(v,i,b),-a.e(u,i,c))
            if d == -1:
                a.add(f'LengthRules.fromNegative p{i} {n} t.chord',
                      chord,-a.e(v,i,b),-a.e(u,i,c))


def leaf(a, x, y, z, name):
    """Transport leaf-neighbour comparisons across all conditional choices."""
    b = a.side[x]
    k = blue(b)
    near = f'e{x}' if x<y else f'e{y}.symm'
    next_edge = f'e{y}' if y<z else f'e{z}.symm'
    if b==2:
        lo = f'h{y}'
    else:
        a.steps.append(f'have back : AtEnd M (7 - (7 - b)) p{y} := by rwa [bd k]')
        lo = 'back'
    a.steps.append(f'have same{x} := {name}.sameSide {k} h{x} {lo} h{z} {near} {next_edge}')
    a.add(f'unitEq same{x}.1',a.e(x,z,b))
    a.add(f'unitEq same{x}.2',a.e(z,x,b))
    for i,j,d in a.children:
        if i != x:
            continue
        for p,s in enumerate(a.side):
            if s != b:
                continue
            term = f'eq{p}_{j}'
            fwd = (-a.e(p,y,-b),a.e(p,j,-b))
            rev = tuple(-v for v in fwd)
            if fwd not in a.wanted and rev not in a.wanted:
                continue
            a.steps.append(f'have {term} := {name}.misses {k} {lo} {near} {red(d)} c{j} h{p}')
            if b != 2:
                a.steps.append(f'rw [bd k] at {term}')
            a.add(f'HiddenRules.implies {term}.mp',*fwd)
            a.add(f'LengthRules.contra {term}.mpr',*rev)


def generate(n):
    with gzip.open(DIR / 'parallel/lengths.json.gz') as f:
        use,indices,hints = json.load(f)[str(n)]
    selection = lengths.problem(n, Selection(indices), use)
    roots = [selection.kept[i] for i in indices]
    side,returns,children,requests,facts = lengths.setup(n)
    witnesses = [requests[i] for i in use]
    a = Graph(side,returns,children,[],False,len(use)+(2 if n == 10 else 0))
    a.wanted = set(map(tuple,roots))
    text = header.replace('Two successive one-way crossings',f'A path on {n} vertices from a leaf')
    text = text.replace('lean/sampling.py','lean/parallel_lengths.py')
    text = text.replace('public import Solution.Theory.RA79.ClauseRules',
                        'public import Solution.Theory.RA79.PathLifting\n'
                        'public import Solution.Theory.RA79.ParallelLengthsRules')
    last = {9:' (g : Leaf M b (p 8))',10:' (g : Leaf M (7 - b) (p 9))',11:''}[n]
    text += f"""theorem ProbePath.fail{n} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{p : ℕ → Ultrafilter X}} (a : ProbePath M b {n} p) (k : Blue b) (r : Red d)
    (f : Leaf M b (p 0)){last}
    (sign12 : first M (p 1) (p 2) = d) (sign21 : first M (p 2) (p 1) = 3 - d)
    (sign23 : first M (p 2) (p 3) = d) (sign32 : first M (p 3) (p 2) = 3 - d) : False := by
"""
    if n == 10:
        text += '  classical\n'
    for i in range(n):
        end = 'high' if i%2==0 else 'low'
        a.steps += [f'let p{i} := p {i}',f'have h{i} := a.{end} {i} (by decide) (by decide)']
    for h,l,w,_ in returns[:n-1]:
        e = f'e{min(h,l)}'
        rev = '' if h<l else '.symm'
        a.steps.extend([f'have {e} := a.edge {min(h,l)} (by decide)',
                        f'obtain ⟨p{w},s{w}⟩ := {e}{rev}.separation k h{h} h{l}',
                        f'have a{w} := s{w}.arch k'])
        a.add(f'unitEq s{w}.left',a.e(h,w,2))
        a.add(f'unitEq s{w}.right',a.e(l,w,-2))
    for i,j,d in facts:
        if j >= n:
            continue
        if d in R:
            a.add(f'unitEq sign{i}{j}',a.e(i,j,d))
        else:
            a.steps.extend([f'have b{i}_{j} := PathTests.missing h{j} (a.miss {i} {j} (by decide) (by decide) (by decide))',
                            f'have m{i}_{j} := orderedJoint b{i}_{j}'])
            a.legs[i,j] = f'm{i}_{j}'
            a.add(f'unitEq b{i}_{j}',a.e(i,j,d))
    a.make()
    if n == 10:
        middle(a,witnesses)
    for z,(i,j,d,t) in enumerate(witnesses,len(a.side)):
        col = blue(side[j]) if i<n and j<n else 'k'
        a.witness(z,i,j,d,t,a.legs[i,j],col)
    a.graph_clauses()
    leaf(a,0,1,2,'f')
    if n != 11:
        leaf(a,n-1,n-2,n-3,'g')
    text += ''.join('  '+s+'\n' for s in a.steps)
    text += emit(roots,hints,a.proof)
    target = DIR.parent / f'ParallelLengths{n}.lean'
    target.write_text(text+'\nend RACatalog.S0N2.RA79.PairSamples\n')
    print(n,len(roots),len(hints),target.stat().st_size,flush=True)


if __name__ == '__main__':
    for length in sys.argv[1:] or (9,10,11):
        generate(int(length))
