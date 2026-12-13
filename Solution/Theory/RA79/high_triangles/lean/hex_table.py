"""Classify the rows of all end probes against one fixed six-cycle.

Run with --search under lake env to replace untrusted CaDiCaL hints.
The default mode generates ordinary Lean proofs using those hints.
"""
import gzip
from itertools import product
import json
from pathlib import Path
import sys
from path_proofs import Graph
from late import LABEL
from sampling import blue, red, emit, header, turns
from hexfinish import R, SIDE, TABLES

T = TABLES[0]
STAGES = ['Normal', 'High', 'Low', 'PairHH','PairHL','PairLH','PairLL','Outside']
HINTS = Path(__file__).with_suffix('.json.gz')


def setup(stage):
    # Separated external pair, then the cycle separations.
    returns = [(6,7,8,0)]
    for i,j in product(range(3),range(3,6)):
        if T[i][j] in R:
            returns.append((i,j,8+len(returns),T[i][j]))
    witnesses = [(i,m,d,r) for h,l,m,_ in returns
                 for i in (h,l) for d,r in product(R,repeat=2)]
    side = list(SIDE)+[0]*7
    extra = 0
    children = []
    if stage in ('High','Low'):
        b = 2 if stage == 'High' else -2
        side.append(b)
        for d in R:
            j = len(side)
            side.extend([-b,0])
            children.append((15,j,d))
            returns.append((15,j,j+1,d) if b==2 else (j,15,j+1,-d))
    elif stage.startswith('Pair'):
        side.extend(2 if c=='H' else -2 for c in stage[-2:])
    elif stage == 'Outside':
        side.extend([2,-2])
        extra = 1
    return side,returns,children,witnesses,extra


def cuts():
    for i in range(6):
        yield i, i//3*3+(i+2)%3


def formula(stage):
    side,returns,ch,wit,extra = setup(stage)
    f,e = turns.sampling(side,returns,ch,wit,extra=extra)
    n = len(side)
    cols = range(n)
    rows = range(n+len(wit)+extra)

    def add(*c):
        f.append(list(c))

    for i,j in product(cols,repeat=2):
        if side[i]==2 and side[j]==-2:
            add(-e(i,j,-2),e(j,i,2))
            add(-e(j,i,2),e(i,j,-2))
    for i,j,d in ch:
        add(-e(i,j,side[j]))
        for h in (i,j):
            add(-e(i,j,-d),e(h,j+1,side[h]))
    for i,j,w,d in returns[:7]:
        add(e(i,w,2))
        add(e(j,w,-2))
    for i,j in cuts():
        for u,v,d in product(rows,cols,R):
            add(-e(u,i,1),-e(v,j,-1),-e(u,v,d))
            add(-e(v,i,1),-e(u,j,-1),-e(u,v,d))
    if stage=='Normal':
        for i,j in product(range(3),range(3,6)):
            add(e(i,j,T[i][j]))
            add(e(j,i,T[j][i]))
        add(e(6,0,1))
        for j in range(3,6):
            add(e(6,j,-2))
        for i,j in ((6,7),(7,6)):
            add(-e(i,j,side[j]))
        add(*[-e(i,j,T[i][j]) for i in range(8) for j in range(6)],e(1,6,2),e(5,7,-2))
        add(-e(6,2,-1),-e(0,2,2),-e(2,0,-1))
        return f
    for i,j in product(range(8),range(6)):
        add(e(i,j,T[i][j]))
    for i,j in ((6,7),(7,6),(1,6),(5,7)):
        add(-e(i,j,side[j]))
    if stage in ('High','Low'):
        for i in range(8):
            if SIDE[i]==side[15]:
                add(*[-e(15,j,T[i][j]) for j in range(6)])
    elif stage=='Outside':
        for i in (6,7):
            for j in range(6):
                add(e(i+9,j,T[i][j]))
            add(-e(n+len(wit),i+9,SIDE[i]))
    elif stage.startswith('Pair'):
        # Two arbitrary probes of known classes. The last 14 Boolean
        # variables indicate their class indices.
        for v,m in ((15,8),(16,6)):
            add(*[index(v,i) for i in range(m)])
            for i in range(m):
                if side[v]!=SIDE[i]:
                    add(-index(v,i))
                    continue
                for j in range(6):
                    add(-index(v,i),e(v,j,T[i][j]))
        for i,j in product(range(8),range(6)):
            if SIDE[i]==side[15] and SIDE[j]==side[16]:
                add(-index(15,i),-index(16,j),-e(15,16,T[i][j]))
    return f


def index(v,i):
    return 10000 + (v-15)*8 + i


def search():
    from directed_search import core
    data = {}
    for stage in STAGES:
        f = formula(stage)
        ix = list(range(len(f)))
        for _ in range(3):
            used,hints = core([f[i] for i in ix])
            ix = [ix[i] for i in used]
        data[stage] = ix,hints
        print(stage,len(f),len(ix),len(hints),flush=True)
    HINTS.write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))


def build(stage,cert):
    indices,hints = cert
    f = formula(stage)
    roots = [f[i] for i in indices]
    del f
    side,returns,ch,wit,extra = setup(stage)
    a = Graph(side,returns,ch,[],False,len(wit)+extra)
    a.wanted = set(map(tuple,roots))
    e = a.e
    s = a.steps
    text = header.replace('Two successive one-way crossings','Comparisons to the six vertices, '+stage)
    text = text.replace('lean/sampling.py','lean/hex_table.py').replace('RA79.ClauseRules','RA79.HexagonTableRules')
    text = text.replace('meta import', 'import Mathlib.Tactic.FinCases\nmeta import')
    text = text.replace('open Filter Deletion Rules','open Filter Deletion Rules Hexagon.Frame')
    text += f"""theorem Hexagon.Frame.test{stage} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    (F : Hexagon.Frame M b d) (k : Blue b) (r : Red d)"""
    if stage!='Normal':
        text += ' (base : F.Normal)'
    if stage=='Normal':
        text += """ :
    F.Normal ∨ (first M F.P (F.H 2) = 3 - d ∧ first M (F.H 0) (F.H 2) = b ∧
      first M (F.H 2) (F.H 0) = 3 - d) := by
  by_contra failure
"""
    elif stage in ('High','Low'):
        text += f"""
    (p15 : Ultrafilter X) (h15 : AtEnd M {LABEL[side[15]]} p15) :
    ∃ i, p15 ∈ F.cell i := by
  by_contra failure
"""
    elif stage=='Outside':
        z = len(side)+len(wit)
        text += f"""
    (x : X) (p15 p16 : Ultrafilter X) (g15 : p15 ∈ F.cell 6) (g16 : p16 ∈ F.cell 7)
    (m15 : Red (first M (pure x) p15)) (m16 : Red (first M (pure x) p16)) : False := by
  let p{z} : Ultrafilter X := pure x
  have h15 : AtEnd M b p15 := g15.1
  have h16 : AtEnd M (7 - b) p16 := g16.1
"""
        for v in [15,16]:
            for j in range(6):
                a.add(f'unitEq (g{v}.2 {j})',e(v,j,T[v-9][j]))
            a.add(f'rb m{v} {blue(side[v])}',-e(z,v,side[v]))
    else:
        text += f"""
    (i15 : Fin 8) (i16 : Fin 6) (p15 p16 : Ultrafilter X)
    (g15 : p15 ∈ F.cell i15) (g16 : p16 ∈ F.cell (Fin.castLE (by decide) i16))
    (t15 : side b i15 = {LABEL[side[15]]})
    (t16 : side b (Fin.castLE (by decide) i16) = {LABEL[side[16]]}) :
    first M p15 p16 = value b d i15 i16 := by
  by_contra failure
  have h15 := g15.1
  have h16 := g16.1
  rw [t15] at h15
  rw [t16] at h16
"""
        for v,m in ((15,8),(16,6)):
            a.add(f'one{m} i{v}',*[index(v,i) for i in range(m)])
            for i in range(m):
                if side[v]!=SIDE[i]:
                    ne = '(neqB k)' if SIDE[i]==2 else '(Ne.symm (neqB k))'
                    a.add(f'wrong{m} t{v} {i} {ne}',-index(v,i))
                else:
                    for j in range(6):
                        name = 'inRow' if v==15 else 'inRow6'
                        a.add(f'{name} g{v}.2 {i} {j}',-index(v,i),e(v,j,T[i][j]))
        for i,j in product(range(8),range(6)):
            a.add(f'wrongLabel failure {i} {j}',-index(15,i),-index(16,j),-e(15,16,T[i][j]))
    for i in range(8):
        s.extend([f'let p{i} := F.point {i}',f'have h{i} : AtEnd M {LABEL[side[i]]} p{i} := F.endPoint {i}'])
    s.extend(['let p8 := F.S','have s8 := F.pair','have a8 := s8.arch k'])
    for i,j,w,d in returns[:7]:
        if d:
            fact = f'F.cycle.diagonal {i}' if d==1 else f'F.cycle.step {j-3}'
            eq = f'F.signs.hl {i}' if d==1 else f'F.signs.back {j-3}'
            s += [f'obtain ⟨p{w},s{w}⟩ := ({fact}).separation k h{i} h{j}',
                  f'have a{w} : Arch M p{i} p{j} p{w} b (first M p{i} p{j}) := s{w}.arch k',
                  f'have z{w} : first M p{i} p{j} = {LABEL[d]} := {eq}',
                  f'rw [z{w}] at a{w}']
        a.add(f'unitEq s{w}.left',e(i,w,2))
        a.add(f'unitEq s{w}.right',e(j,w,-2))
    a.add('rb (F.pair.hits k).1 (br k)',-e(6,7,-2))
    a.add('rb (F.pair.hits k).2 k',-e(7,6,2))
    if stage=='Normal':
        for i,j in product(range(3),range(3,6)):
            t=T[i][j]
            if t in R:
                p,q = ('hl','lh') if t==1 else ('back','forward')
                a.add(f'unitEq (F.signs.{p} {j-3})',e(i,j,t))
                a.add(f'unitEq (F.signs.{q} {j-3})',e(j,i,-t))
            else:
                s += [f'have n{i} : ¬ JointRed M p{i} p{j} := fun t ↦ (F.cycle.edges {i} {j-3}).mp t rfl']
                a.add(f'unitEq (PathTests.missing h{j} n{i})',e(i,j,t))
                a.add(f'unitEq (PathTests.missing h{i} (fun x ↦ n{i} x.symm))',e(j,i,-t))
        a.add('unitEq F.start',e(6,0,1))
        for j in range(3,6):
            a.add(f'unitEq (F.outside {j-3})',e(6,j,-2))
        s += ['have noTable']
        for i,j in product(range(8),range(6)):
            s += [f'    (x{i}{j} : first M p{i} p{j} = {LABEL[T[i][j]]})']
        s += ['    (a : first M p1 p6 ≠ b) (z : first M p5 p7 ≠ 7 - b) : False := by',
              '  refine failure (.inl ⟨?_,a,z⟩)','  intro i j',
              '  fin_cases i <;> fin_cases j <;> assumption',
              'have noTurn : first M p6 p2 = 3 - d → first M p0 p2 = b → first M p2 p0 = 3 - d → False :=',
              '  fun x y z ↦ failure (.inr ⟨x,y,z⟩)']
        a.add('noTable',*[-e(i,j,T[i][j]) for i in range(8) for j in range(6)],e(1,6,2),e(5,7,-2))
        a.add('noTurn',-e(6,2,-1),-e(0,2,2),-e(2,0,-1))
    else:
        for i,j in product(range(8),range(6)):
            a.add(f'unitEq (base.rows {i} {j})',e(i,j,T[i][j]))
        a.add('base.high',-e(1,6,2))
        a.add('base.low',-e(5,7,-2))
    if stage in ('High','Low'):
        for i in range(8):
            if SIDE[i]==side[15]:
                s.append(f'have no{i}')
                for j in range(6):
                    s.append(f'    (x{j} : first M p15 p{j} = {LABEL[T[i][j]]})')
                s.extend(['    : False := by',f'  refine failure ⟨{i},h15,?_⟩',
                          '  intro j','  fin_cases j <;> assumption'])
                a.add(f'no{i}',*[-e(15,j,T[i][j]) for j in range(6)])
    a.make()
    a.graph_clauses()
    for z,(i,w,u,v) in enumerate(wit,len(side)):
        joint = f'a{w}.hw' if side[i]==2 else f'(a{w}.wl.revBlue k)'
        a.witness(z,i,w,u,v,joint,blue(side[i]))
    for i,j in cuts():
        kind = 'H' if i<3 else 'L'
        for u,v,d in product(a.rows,a.probes,R):
            args = f'F k r {i%3} p{u} p{v} {red(d)}'
            a.add(f'cut{kind} {args}',-e(u,i,1),-e(v,j,-1),-e(u,v,d))
            a.add(f'cut{kind}R {args}',-e(v,i,1),-e(u,j,-1),-e(u,v,d))
    text += ''.join('  '+s+'\n' for s in a.steps)
    text += emit(roots,hints,a.proof)
    out = HINTS.parents[2]/('HexagonTable'+stage+'.lean')
    out.write_text(text+'\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    if '--search' in sys.argv:
        search()
    data = json.loads(gzip.decompress(HINTS.read_bytes()))
    for stage in STAGES:
        build(stage,data[stage])
