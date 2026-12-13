"""Lean proofs of the tests for an unpaired source, using rectangle certificates."""
import json

from sampling import DIR, bad, blue, emit, forbidden, header, red
from late import Late
import paired
import partner_sign
import unpaired_path
import unpaired_sign


def test(source, case=None):
    """Capture the sampling block used by the original test."""
    original = source.sampling
    data = {}

    def record(side, returns, children, witnesses, overlap=False, extra=0):
        data.update(side=side, returns=returns, children=children, witnesses=witnesses,
                    overlap=overlap, extra=extra)
        return original(**data)

    source.sampling = record
    try:
        formula = source.problem() if case is None else source.problem(case)
    finally:
        source.sampling = original
    cert = json.loads((DIR / 'rectangle' / (source.__name__ + '.json')).read_text())
    indices, hints = cert if case is None else cert[str(case)]
    a = Late(**data)
    a.roots, a.hints = [formula[i] for i in indices], hints
    return a


def finish(a, name, title, theorem):
    s = header.replace('Two successive one-way crossings', title)
    s = s.replace('lean/sampling.py', 'lean/partner_proofs.py')
    s = s.replace('RA79.ClauseRules', 'RA79.PartnerRules')
    s += theorem + ''.join('  ' + t + '\n' for t in a.steps)
    s += emit(a.roots, a.hints, a.proof)
    (DIR.parent / (name + '.lean')).write_text(s + '\nend RACatalog.S0N2.RA79.PairSamples\n')


def choose(a, i, j, d):
    """Add a conditional companion and the arch in high-to-low order."""
    s = a.side[i]
    a.steps.extend([
        f'obtain ⟨p{j},p{j+1},v{j}⟩ := conditional (M := M) p{i} {blue(s)} {red(d)}',
        f'have c{j} := v{j}.mixed',
    ])
    if s == 2:
        a.steps.extend([f'have a{j+1} := c{j}.arch h{i}', f'have h{j} := c{j}.lo'])
    else:
        a.steps.extend([f'have a{j+1} := c{j}.backArch k {red(d)} h{i}',
                        f'have h{j} := a{j+1}.hi'])


def no_partner(a, signs=False):
    for j, s in enumerate(a.side):
        if s != -2:
            continue
        a.add(f'rejectPartners h0 n0 h{j}', a.e(0,j,-2), a.e(j,0,2))
        if signs:
            a.add(f'rejectNegative r (s0 p{j} h{j}).1', -a.e(0,j,-1))
            a.add(f'rejectNegative r (s0 p{j} h{j}).2', -a.e(j,0,-1))


def single_sign():
    a = test(unpaired_sign)
    theorem = """theorem singleSignConflict {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p3 : Ultrafilter X} (k : Blue b) (r : Red d)
    (h0 : AtEnd M b p0) (n0 : ¬ HasPartner M b p0)
    (h1 : AtEnd M (7 - b) p1) (h3 : AtEnd M (7 - b) p3)
    (u1 : first M p0 p1 = d) (u3 : first M p0 p3 = 3 - d) : False := by
  classical
  obtain ⟨p2,v1⟩ := conditionalOfFirst k r h1 u1
  obtain ⟨p4,v3⟩ := conditionalOfFirst k (rr r) h3 u3
  have c1 := v1.mixed
  have c3 := v3.mixed
  have a2 := c1.arch h0
  have a4 := c3.arch h0
"""
    for args in a.children[2:]:
        choose(a, *args)
    a.start(19)
    a.add('unitEq u1', a.e(0,1,1))
    a.add('unitEq u3', a.e(0,3,-1))
    x,y,z = list(a.rows)[-3:]
    a.steps.extend([
        'obtain ⟨x,tx⟩ := (genericRow M p0 F19).exists',
        f'let p{x} : Ultrafilter X := pure x',
        'have xl := (tx p1 m19_1).trans u1',
        'have xn := (tx p3 m19_3).trans u3',
        'obtain ⟨y,⟨p19,p20,t19⟩,xy⟩ := ((v7.retain F19).and (firstPureLate xl)).exists',
        f'let p{y} : Ultrafilter X := pure y',
        'have jxy := orderedJoint xy',
    ])
    a.inherit(x,0,19,'tx')
    a.copy(y,1,7,19,19,-1)
    a.prefix(21)
    a.steps.extend([
        'obtain ⟨z,⟨p21,p22,t21⟩,⟨p23,p24,t23⟩,xz⟩ :=',
        '  ((v9.retain F21).and ((v11.retain F21).and (firstPureLate xn))).exists',
        f'let p{z} : Ultrafilter X := pure z',
        'have jxz := orderedJoint xz',
    ])
    a.copy(z,3,9,21,21,1)
    a.copy(z,3,11,23,21,-1,False)
    a.joint(x,y,1,'jxy')
    a.joint(x,z,-1,'jxz')
    for j in (19,21,23):
        a.steps.append(f'have f{j} := h{j}.escapes k')
    no_partner(a)
    finish(a, 'SingleSignConflict', 'Two outgoing signs at an unpaired probe', theorem)


def guarded_legs(a, z, i, j, u, v, guard, proof):
    """The witness constraints are only active outside the guard."""
    variables = []
    for n, lit in enumerate(guard):
        pi,pj,d = a.decode(lit)
        label = {1: 'd', -1: '3 - d'}[d]
        variables.append(f'(g{n} : first M p{pi} p{pj} ≠ {label})')
    for x, sign, part in [(i,u,1),(j,v,2)]:
        for r, s, t in bad:
            if r == sign:
                for k in a.probes:
                    term = f'leftRev {forbidden(r,s,t)} ({proof} p{k}).{part}'
                    if guard:
                        term = f"(fun {' '.join(variables)} ↦ {term})"
                    a.add(term, *guard, -a.e(x,k,t), -a.e(z,k,s))


def partner(case):
    a = test(partner_sign, case)
    e = a.e
    pl = 'd' if not case else '3 - d'
    lp = '3 - d' if not case else 'd'
    ext = ['', '\n    (ph : first M p5 p0 = b)', '\n    (hp : first M p0 p5 = 3 - d)'][case]
    sign = red(1 if not case else -1)
    theorem = f"""theorem partnerConflict{case} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{p0 p1 p3 p4 p5 p6 : Ultrafilter X}} (k : Blue b) (r : Red d)
    (u : PartnerInstance M p0 p1 p3 p4 p5 p6 b d)
    (pl : first M p5 p1 = {pl}) (lp : first M p1 p5 = {lp}){ext} : False := by
  classical
  have n0 := u.alone
  have s0 := u.signs
  have h0 := u.way.hi
  have h1 := u.way.lo
  have h5 := u.sep.hi
  obtain ⟨p2,v1⟩ := conditionalOfFirst k r h1 u.way.forward
  have v3 := u.companion
  have c1 := v1.mixed
  have c3 := v3.mixed
  have h3 := c3.lo
  have a2 := c1.arch h0
  have a4 := c3.arch h0
  have a6 := (conditionalOfSeparator k {sign} h1 pl u.sep.left u.sep.right).mixed.arch h5
"""
    for args in a.children[2:]:
        choose(a, *args)
    n = len(a.side)
    _, samples, keep = partner_sign.params[case]
    early = n - 2 * len(keep)
    a.start(early)
    for term, i, j, d in [('u.way.forward',0,1,1), ('u.miss',0,3,-2),
                          ('u.sep.left',5,6,2), ('u.sep.right',1,6,-2),
                          ('pl',5,1,-1 if case else 1), ('lp',1,5,1 if case else -1)]:
        a.add('unitEq ' + term, e(i,j,d))
    if case == 1:
        a.add('unitEq ph', e(5,0,2))
    if case == 2:
        a.add('unitEq hp', e(0,5,-1))
    x = n + len(partner_sign.witnesses[case])
    z = x + len(samples)
    a.steps.extend([
        f'obtain ⟨x,p{early},p{early+1},t{early}⟩ := (v3.retain F{early}).exists',
        f'let p{x} : Ultrafilter X := pure x',
        f'have xn := (t{early}.oldP p3 m{early}_3).trans u.miss',
    ])
    a.copy(x,0,3,early,early,-1)
    a.steps.append(f'have f{early} := h{early}.escapes (br k)')
    if case == 2:
        a.prefix(13)
        a.steps.extend([
            'have xl := (t11.oldP p1 m11_1).trans u.way.forward',
            'obtain ⟨y,⟨p13,p14,t13⟩,xy⟩ := ((v7.retain F13).and (firstPureLate xl)).exists',
            f'let p{x+1} : Ultrafilter X := pure y',
        ])
        a.copy(x+1,1,7,13,13,-1)
        a.steps.append('have f13 := h13.escapes k')
        # The retained side in partner_sign.py points from middle to target.
        a.joint(14,13,-2,'t13.side')
    a.prefix(n)
    a.steps.extend([
        f'obtain ⟨z,tz,xz⟩ := ((genericRow M p3 F{n}).and (firstPureLate xn)).exists',
        f'let p{z} : Ultrafilter X := pure z',
        'have jxz := orderedJoint xz',
    ])
    a.inherit(z,3,n,'tz')
    for i in samples:
        other, lab = (x+1,'xy') if i == 1 else (z,'xz')
        eq = 'u.way.forward' if i == 1 else 'u.miss'
        a.steps.extend([
            f'have conj{i} (T : Ultrafilter X) :',
            f'    code.cyc (first M p0 p{i}) (first M p{other} T) (first M p{x} T) = true := by',
            f'  rw [{eq}]',
            f'  exact (orderedJoint {lab}).after T',
        ])
        for u,v,w in bad:
            for j in a.probes:
                a.add(f'Rules.forbid {forbidden(u,v,w)} (conj{i} p{j})',
                      -e(0,i,u), -e(other,j,v), -e(x,j,w))
    guard_rows = [w for w in partner_sign.witnesses[case] if w[0] < 0]
    for j, (_,i,u,v) in enumerate(guard_rows,n+len(a.witnesses)):
        # Since x,z have blue comparison, both requests are unconditional.
        if u == -1:
            a.steps.append(f'obtain ⟨p{j},q{j}⟩ := jxz.redWitnessRow (br k) (rr r) r')
            guard = [e(0,i,-1)]
        else:
            a.steps.append(f'obtain ⟨p{j},q{j}⟩ := jxz.blueRedWitness (br k) (rr r)')
            guard = []
        guarded_legs(a,j,x,z,u,v,guard,f'q{j}')
    no_partner(a,True)
    finish(a, f'PartnerConflict{case}', 'Comparisons with the partner of a target', theorem)


def final_pair():
    a = test(paired)
    e = a.e
    theorem = """theorem pairedConflict {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p5 p6 p2 p4 : Ultrafilter X} (k : Blue b) (r : Red d)
    (o : OneWay M p0 p1 b d) (v5 : Conditional M p0 p5 p6 b (3 - d))
    (miss : first M p0 p5 = 7 - b) (s : Separates M p2 p1 p4 b)
    (pl : first M p2 p1 = 3 - d) (ph : first M p2 p0 = d)
    (hp : first M p0 p2 = b) : False := by
  classical
  have h0 := o.hi
  have h1 := o.lo
  have h2 := s.hi
  obtain ⟨p3,v1,retain⟩ := orderedRetained k r h1 o.forward
  have c1 := v1.mixed
  have c5 := v5.mixed
  have h5 := c5.lo
  have a3 := c1.arch h0
  have a4 := (conditionalOfSeparator k (rr r) h1 pl s.left s.right).mixed.arch h2
  have a6 := c5.arch h0
"""
    for args in a.children[2:]:
        choose(a, *args)
    # Several witnesses need the late columns, so allocate all of them last.
    witnesses, a.witnesses = a.witnesses, []
    a.start(11)
    for term, i, j, d in [('o.forward',0,1,1), ('o.backward',1,0,2), ('miss',0,5,-2),
                          ('s.left',2,4,2), ('s.right',1,4,-2), ('hp',0,2,2),
                          ('ph',2,0,1), ('pl',2,1,-1)]:
        a.add('unitEq ' + term, e(i,j,d))
    x,y = list(a.rows)[-2:]
    a.steps.extend([
        'obtain ⟨x,⟨p11,t11⟩,p12,p13,t12⟩ := ((retain F11).and (v5.retain F11)).exists',
        f'let p{x} : Ultrafilter X := pure x',
        'have f11 := t11.free',
        'have w11 := t11.window k',
    ])
    a.inherit(11,3,11,'t11.oldV')
    a.add('unitEq t11.sign',e(x,1,1))
    a.add('unitEq t11.mark',e(x,11,2))
    a.joint(11,1,2,'t11.side')
    a.copy(x,0,5,12,11,-1)
    a.steps.extend(['have f12 := h12.escapes (br k)', 'have w13 := t12.window k'])
    a.prefix(14)
    a.steps.extend([
        'obtain ⟨y,p14,p15,t14⟩ := (v9.retain F14).exists',
        f'let p{y} : Ultrafilter X := pure y',
    ])
    a.copy(y,5,9,14,14,-1)
    a.steps.extend(['have f14 := h14.escapes k', 'have w15 := t14.backWindow k'])
    a.joint(15,14,-2,'t14.side')
    for w in (11,13,15):
        a.marks(w)
    for z,(i,j,u,v) in enumerate(witnesses,len(a.side)):
        if i == x:
            joint, colour = '(orderedJoint t11.mark)', 'k'
        elif i == y:
            joint, colour = '(orderedJoint t14.mark)', '(br k)'
        elif (i,j) in a.legs:
            joint, colour = a.legs[i,j], 'k'
        else:
            joint, colour = f'({a.legs[j,i]}.revBlue k)', '(br k)'
        a.witness(z,i,j,u,v,joint,colour)
    finish(a, 'PairedConflict', 'The last case of an unpaired source', theorem)


def path(sign):
    a = test(unpaired_path, sign)
    e = a.e
    name = 'Positive' if sign == 1 else 'Negative'
    last = 'd' if sign == 1 else '3 - d'
    extra = '' if sign == 1 else """
    (v11 : Conditional M p0 p11 p12 b (3 - d)) (miss : first M p0 p11 = 7 - b)"""
    given = '' if sign == 1 else ' p11 p12'
    theorem = f"""theorem unpairedPath{name} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{p2 p0 p1 p4{given} p3 p5 p8 p10 : Ultrafilter X}} (k : Blue b) (r : Red d)
    (u : OneWay M p2 p0 (7 - b) d) (o : OneWay M p0 p1 b d)
    (v : OneWay M p1 p4 (7 - b) d)
    (n0 : ¬ HasPartner M b p0) (n1 : ¬ HasPartner M (7 - b) p1)
    (s0 : IncidentSign M b p0 d) (s1 : IncidentSign M (7 - b) p1 d){extra}
    (s : Separates M p3 p2 p8 b) (t : Separates M p4 p5 p10 b)
    (ak : first M p2 p3 = 3 - d) (ka : first M p3 p2 = d)
    (qp : first M p5 p4 = {last}) : False := by
  classical
  have h0 := o.hi
  have h1 := o.lo
  have h2 := u.hi
  have h3 := s.hi
  have h4 := t.hi
  have h5 := t.lo
  obtain ⟨p6,a6⟩ := (orderedJoint o.forward).arch k r h0 h1
  obtain ⟨p7,a7⟩ := ((orderedJoint u.forward).revRed r).arch k (rr r) h0 h2
  have a8 := (conditionalOfSeparator k r h2 ka s.left s.right).mixed.arch h3
  obtain ⟨p9,a9⟩ := ((orderedJoint v.forward).revRed r).arch k (rr r) h4 h1
  have reverse := (orderedJoint qp).revRed {red(sign)}
"""
    if sign == -1:
        theorem += """  rw [rd r] at reverse
  have c11 := v11.mixed
  have h11 := c11.lo
  have a12 := c11.arch h0
"""
        a.add('unitEq miss',e(0,11,-2))
    theorem += f"""  have a10 : Arch M p4 p5 p10 b {'(3 - d)' if sign == 1 else 'd'} :=
    ⟨h4,h5,reverse,orderedJoint t.left,by
      have j := (orderedJoint t.right).revBlue (br k)
      rwa [bd k] at j⟩
  have avoid (P : Ultrafilter X) (h : AtEnd M b P) :
      first M p1 P ≠ b → first M P p1 ≠ 7 - b → False := by
    have g := rejectPartners h1 n1 (L := P) (by rwa [bd k])
    rwa [bd k] at g
  have avoidSep (P : Ultrafilter X) (h : AtEnd M b P) (W : Ultrafilter X) :
      first M p1 W = 7 - b → first M P W = b → False := by
    have g := rejectSeparator (br k) h1 n1 (L := P) (by rwa [bd k]) W
    rwa [bd k] at g
  have pos (P : Ultrafilter X) (h : AtEnd M b P) := s1 P (by rwa [bd k])
"""
    witnesses, a.witnesses = a.witnesses, []
    a.make(skip=int(sign == -1))
    for term,i,j,d in [
        ('o.forward',0,1,1), ('o.backward',1,0,2), ('u.forward',2,0,1), ('u.backward',0,2,-2),
        ('ka',3,2,1), ('ak',2,3,-1), ('s.left',3,8,2), ('s.right',2,8,-2),
        ('v.forward',1,4,1), ('v.backward',4,1,-2), ('t.left',4,10,2), ('t.right',5,10,-2),
        ('qp',5,4,sign),
    ]:
        a.add('unitEq ' + term, e(i,j,d))
    no_partner(a,True)
    for j,s in enumerate(a.side):
        if s == 2:
            a.add(f'avoid p{j} h{j}',e(1,j,2),e(j,1,-2))
            a.add(f'rejectNegative r (pos p{j} h{j}).1',-e(1,j,-1))
            a.add(f'rejectNegative r (pos p{j} h{j}).2',-e(j,1,-1))
            for w in a.probes:
                a.add(f'avoidSep p{j} h{j} p{w}',-e(1,w,-2),-e(j,w,2))
        if s == -2:
            for w in a.probes:
                a.add(f'rejectSeparator k h0 n0 h{j} p{w}',-e(0,w,2),-e(j,w,-2))
    for z,(i,j,u,v) in enumerate(witnesses,len(a.side)):
        if (i,j) in a.legs:
            joint, colour = a.legs[i,j], 'k'
        else:
            joint, colour = f'({a.legs[j,i]}.revBlue k)', '(br k)'
        a.witness(z,i,j,u,v,joint,colour)
    # The optional witness at H,K is requested only for legal signs.
    requests = [w for w in unpaired_path.allw(sign) if w[:2] == (0,3)]
    for z,(i,j,u,v) in enumerate(requests,len(a.side)+len(witnesses)):
        same = u == v
        lemma = 'sameWitness' if same else 'oppositeWitness'
        a.steps.append(f'obtain ⟨p{z},q{z}⟩ := {lemma} k {red(u)} p0 h3')
        if u == -1:
            a.steps.append(f'rw [rd r] at q{z}')
        guard = [e(0,3,1),e(0,3,-1)] if same else [e(0,3,u)]
        args = ('g0 g1' if u == 1 else 'g1 g0') if same else 'g0'
        guarded_legs(a,z,i,j,u,v,guard,f'q{z} {args}')
    finish(a, 'UnpairedPath' + name, 'A path with two unpaired middle probes', theorem)


if __name__ == '__main__':
    single_sign()
    for case in range(3):
        partner(case)
    final_pair()
    for sign in [1, -1]:
        path(sign)
