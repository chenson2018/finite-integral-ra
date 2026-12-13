"""Two short alternatives to the projection in parallel/next.py.

Choose low G as a negative target of W when H,J is not forward blue.
Otherwise take a cyclic red path on the ordered blue pair H,J and
take G as a negative target of that path's middle. No projection is
needed in either branch. Regeneration uses standard Python. Optional
--search replaces the untrusted hints using python-sat.
"""
import gzip
import json
import sys
from itertools import product
from late import Late
from sampling import DIR, header, info, emit, A, R, bad
import next as test

HINTS = DIR / 'lean/next_direct.json.gz'


def extra(data, blue_case):
    def e(i, j, d):
        return 1 + 4 * (i * 25 + j) + A.index(d)

    yield [e(0,5,2) if blue_case else -e(0,5,2)]
    # The auxiliary G (index 9) can be any low probe. At the chosen
    # parent, take a conditional target in the negative sign.
    p = 63 if blue_case else 2
    for a,b,c in bad:
        if a == -1:
            for k in range(25):
                yield [-e(9,k,b),-e(p,k,c)]
        if b == -1 and p < 25:
            for k in range(63):
                yield [-e(k,p,a),-e(k,9,c)]
    for w in (2,4,6,8):
        yield [-e(p,w,-1),e(9,w,2)]
    if not blue_case:
        return
    # Row 63 sees the first seven columns and has the two red legs.
    for k in range(7):
        yield [e(63,k,d) for d in A]
        if data['side'][k]:
            yield [-e(63,k,-data['side'][k])]
        for a,b,c in bad:
            for j in range(7):
                yield [-e(63,k,a),-e(k,j,b),-e(63,j,c)]
        if data['side'][k]:
            for w,r in product((2,4,6),R):
                yield [-e(63,w,r),-e(63,k,r),e(k,w,-data['side'][k])]
    for h,l,w,d in data['returns']:
        for i,j,r in [(h,w,2),(w,l,2),(h,l,d)]:
            if max(i,j) < 7:
                for a,b,c in bad:
                    if b == r:
                        yield [-e(63,i,a),-e(63,j,c)]
    for i,d in [(0,1),(5,-1)]:
        for a,b,c in bad:
            if a == d:
                for k in range(7):
                    yield [-e(i,k,c),-e(63,k,b)]


def search(formula):
    from pysat.solvers import Solver
    with Solver(name='glucose4', bootstrap_with=formula, with_proof=True) as s:
        if s.solve():
            raise ValueError("unexpected model")
        return [[int(x) for x in line.split()[:-1]] for line in s.get_proof()
                if not line.startswith('d') and len(line.split()) > 1]


def proof(blue_case, data, formula, hints):
    name = 'nextBlue' if blue_case else 'nextOther'
    a = Late(**data)
    e = a.e
    if blue_case:
        a.rows = range(64)
    text = header.replace('Two successive one-way crossings','Separation at the next companion')
    text = text.replace('lean/sampling.py','lean/next_direct.py')
    text = text.replace('public import Solution.Theory.RA79.ClauseRules',
        'public import Solution.Theory.RA79.Retained\npublic import Solution.Theory.RA79.CrossSeparation')
    text += f"""theorem {name} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    (k : Blue b) (r : Red d) {{p0 p1 p2 p3 p4 p5 p6 p7 p8 : Ultrafilter X}}
    (u : FailedReturn M p0 p1 p2 b d)
    (v3 : Conditional M p0 p3 p4 b (3 - d))
    (lw : first M p1 p2 = 7 - b) (ln : first M p1 p3 = d)
    (nl : first M p3 p1 = 3 - d) (hn : first M p0 p3 = 3 - d)
    (failure : ¬ ∃ S, Separates M p0 p3 S b)
    (v5 : Conditional M p3 p5 p6 (7 - b) (3 - d))
    (v7 : Conditional M p1 p7 p8 (7 - b) d)
    (jt : first M p5 p6 = b) (nt : first M p3 p6 = 7 - b)
    (jl : first M p5 p1 = 7 - b) ({'lj' if blue_case else '_lj'} : first M p1 p5 = b)
    (np : ¬ (first M p7 p1 = 3 - d ∧ first M p1 p7 = 3 - d))
    (nj : ¬ (first M p3 p0 = d ∧ first M p3 p5 = d ∧ first M p5 p3 = d))
    (branch : first M p0 p5 {"=" if blue_case else "≠"} b) : False := by
  classical
  have h0 := u.sides.hi
  have h1 := u.sides.lo
  have a2 : Arch M p0 p1 p2 b d :=
    ⟨h0,h1,orderedJoint u.forward,u.sides.hw,u.sides.wl⟩
  have c3 := v3.mixed
  have a4 := c3.arch h0
  have h3 := c3.lo
  have c5 := v5.mixed
  have a6 := c5.backArch k (rr r) h3
  have h5 := a6.hi
  have c7 := v7.mixed
  have a8 := c7.backArch k r h1
  have h7 := a8.hi
  have no1 (Q : Ultrafilter X) (f : Escapes Q) :
      first M p0 Q = b → first M p1 Q = 7 - b → False :=
    fun h l ↦ u.failure ⟨Q,h0,h1,f,h,l⟩
  have no3 (Q : Ultrafilter X) (f : Escapes Q) :
      first M p0 Q = b → first M p3 Q = 7 - b → False :=
    fun h l ↦ failure ⟨Q,h0,h3,f,h,l⟩
  have noP : first M p7 p1 = 3 - d → first M p1 p7 = 3 - d → False :=
    fun x y ↦ np ⟨x,y⟩
  have noJ : first M p3 p0 = d → first M p3 p5 = d → first M p5 p3 = d → False :=
    fun x y z ↦ nj ⟨x,y,z⟩
"""
    if blue_case:
        a.witness(63,0,5,1,-1,'(orderedJoint branch)','k')
        a.add('unitEq branch',e(0,5,2))
    else:
        a.add('branch',-e(0,5,2))
    p = 63 if blue_case else 2
    a.steps += [f'obtain ⟨p9,_,c9⟩ := mixed (M := M) p{p} k (rr r)','have h9 := c9.lo']
    a.joint(p,9,-1,'c9.hl')
    for w in [2,4,6,8]:
        a.add(f'childUp w{w} c9',-e(p,w,-1),e(9,w,2))
    a.make(skip=3)
    a.steps.remove('have f24 := h24.escapes k')
    a.prefix(24)
    a.steps += [
        'have g : ∀ᶠ w in p2, ∀ T ∈ F24, first M (pure w) T = first M p2 T := by',
        '  have m : ∀ᶠ w in p2, ∀ T ∈ F24.toFinset, first M (pure w) T = first M p2 T := by',
        '    apply (eventually_all_finset _).mpr',
        '    exact fun T _ ↦ (read M p2 T).mono fun _ e ↦ firstPureOfEventually e',
        '  simpa only [List.mem_toFinset] using m',
        'obtain ⟨_,y,w,_,⟨p24,_,t24⟩,tw,_,_,wy⟩ := u.path.sample',
        '  (Eventually.of_forall fun _ ↦ trivial) (v7.retain F24) g',
        'let p57 : Ultrafilter X := pure y',
        'let p58 : Ultrafilter X := pure w',
        'have h24 := t24.backTarget k',
        'have f24 := h24.escapes k',
        'have jwy := orderedJoint ((firstPurePure M w y).trans wy)']
    a.add('unitEq t24.sign',e(57,24,1))
    a.inherit(24,7,24,'t24.oldU')
    a.inherit(57,1,24,'t24.oldP')
    a.inherit(58,2,24,'tw')
    a.joint(58,57,2,'jwy')
    for z,(s,t) in enumerate(product(R,R),59):
        a.witness(z,57,58,s,t,'(jwy.revBlue k)')
    for i in a.probes:
        for l in (1,3):
            a.add(f'no{l} p{i} f{i}',-e(0,i,2),-e(l,i,-2))
    a.add('noP',-e(7,1,-1),-e(1,7,-1))
    a.add('noJ',-e(3,0,1),-e(3,5,1),-e(5,3,1))
    for i,j,d,t in [(0,1,1,'u.forward'),(1,0,-1,'u.backward'),(0,2,-1,'u.mark'),
                    (1,2,-2,'lw'),(0,3,-1,'hn'),(1,3,1,'ln'),(3,1,-1,'nl'),
                    (5,6,2,'jt'),(3,6,-2,'nt'),(5,1,-2,'jl'),(1,5,2,'lj')]:
        a.add('unitEq '+t,e(i,j,d))
    text += ''.join('  '+s+'\n' for s in a.steps)
    text += emit(formula,hints,a.proof)
    (DIR.parent/(name[0].upper()+name[1:]+'.lean')).write_text(
        text+'\nend RACatalog.S0N2.RA79.PairSamples\n')


if __name__ == '__main__':
    (rows,_),data = info(test,-2)
    formulas = [rows+list(extra(data,c)) for c in (False,True)]
    if '--search' in sys.argv:
        proofs = [search(formula) for formula in formulas]
        HINTS.write_bytes(gzip.compress(json.dumps(proofs).encode(),mtime=0))
    else:
        proofs = json.loads(gzip.decompress(HINTS.read_bytes()))
    for case in (0,1):
        proof(case,data,formulas[case],proofs[case])
