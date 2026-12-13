"""Generate proofs for retained choices in hit.py, sign.py and mismatch.py."""
from sampling import Sampling, header, DIR, red, blue, A, bad, forbidden, emit, json, sys, product

sys.path.insert(0, str(DIR / 'rectangle'))
import hit, sign, mismatch

LABEL = {1:'d', -1:'(3 - d)', 2:'b', -2:'(7 - b)'}


class Late(Sampling):
    def prefix(self, size):
        self.steps.append(f'let F{size} := [' + ','.join(f'p{i}' for i in range(size)) + ']')
        for j in range(size):
            self.steps.append(f'have m{size}_{j} : p{j} ∈ F{size} := by simp [F{size}]')

    def inherit(self, i, p, size, agree):
        e = self.e
        for j,s in product(range(size),A):
            self.add(f'Rules.agree {LABEL[s]} ({agree} p{j} m{size}_{j})',-e(p,j,s),e(i,j,s))

    def copy(self, row, parent, child, u, size, s, keep=True):
        e = self.e
        v = u+1
        if keep:
            self.inherit(row,parent,size,f't{u}.oldP')
        self.inherit(u,child,size,f't{u}.oldU')
        self.inherit(v,child+1,size,f't{u}.oldV')
        self.add(f'unitEq t{u}.sign',e(row,u,s))
        self.add(f'unitEq t{u}.mark',e(row,v,-self.side[u]))
        self.steps.append(f'have f{v} := t{u}.free')
        if self.side[u] == -2:
            self.steps.append(f'have h{u} := t{u}.target')
            self.joint(v,u,2,f't{u}.side')
        else:
            self.steps.append(f'have h{u} := t{u}.backTarget k')
            self.steps.append(f'have b{v} := t{u}.backSide k')
            self.joint(u,v,2,f'b{v}')

    def witness(self, z, i, j, a, b, joint, colour='(br k)'):
        e = self.e
        why = f'{joint}.redWitnessRow {colour} {red(a)} {red(b)}' if colour else f'{joint}.cyclicWitness r'
        self.steps.append(f'obtain ⟨p{z},q{z}⟩ := {why}')
        for x,d,leg in [(i,a,1),(j,b,2)]:
            for s,t,u in bad:
                if s == d:
                    for k in self.probes:
                        n = forbidden(s,t,u)
                        self.add(f'Rules.left {n} (q{z} p{k}).{leg}',-e(z,k,t),-e(x,k,u))
                        self.add(f'leftRev {n} (q{z} p{k}).{leg}',-e(x,k,u),-e(z,k,t))

    def start(self, early):
        self.make(skip=len(self.children))
        self.steps = [s for s in self.steps if not any(s.startswith(f'have f{i} :=')
                      for i in range(early,len(self.side)))]
        for i,j,s in self.children:
            self.joint(i,j,s,f'c{j}.hl')
        self.prefix(early)

    def finish(self, src, title, theorem, name, start):
        indices,hints = json.loads((DIR/'rectangle'/(src.__name__+'.json')).read_text())
        f = src.problem()
        h = header.replace('Two successive one-way crossings',title).replace('lean/sampling.py','lean/late.py')
        h = h.replace('public import Solution.Theory.RA79.ClauseRules',
                      'public import Solution.Theory.RA79.Retained')
        s = h + theorem + ' := by\n  classical\n' + start
        s += ''.join('  '+t+'\n' for t in self.steps)
        s += emit([f[i] for i in indices],hints,self.proof)
        (DIR.parent/(name+'.lean')).write_text(s+'\nend RACatalog.S0N2.RA79.PairSamples\n')


def opposite(target):
    is_hit = target is hit
    size = 9 if is_hit else 11
    children = [(0,1,1),(0,3,-1),(1,5,1)]
    side = [2,-2,0,-2,0,2,0,2,0]
    if is_hit:
        children += [(3,7,-1)]
        side += [-2,0,-2,0,2,0]
    else:
        children += [(1,7,-1),(3,9,-1)]
        side += [2,0,-2,0,-2,0]
    returns = [(i,j,j+1,s) if side[i]==2 else (j,i,j+1,-s) for i,j,s in children]
    a = Late(side,returns,children,[],False,6 if is_hit else 5)
    e = a.e
    name = 'HitConflict' if is_hit else 'SignConflict'
    theorem = f"""theorem {target.__name__}Conflict {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    (k : Blue b) (r : Red d) {{p0 p1 p2 p3 p4 : Ultrafilter X}}
    (h0 : AtEnd M b p0)
    (v1 : Conditional M p0 p1 p2 b d) (v3 : Conditional M p0 p3 p4 b (3 - d))
    (u0 : first M p0 p1 = 7 - b)
"""
    if is_hit:
        theorem += """    (u1 : first M p0 p3 = 7 - b) (u2 : Red (first M p1 p0)) : False"""
    else:
        theorem += """    (u1 : first M p0 p3 = d)
    (one : ∀ A B C D, Conditional M p1 A B (7 - b) d →
      Conditional M p1 C D (7 - b) (3 - d) → first M p1 A = b → first M p1 C = b → False) : False"""
    start = """  have c1 := v1.mixed
  have c3 := v3.mixed
  have h1 := c1.lo
  have h3 := c3.lo
  have a2 := c1.arch h0
  have a4 := c3.arch h0
"""
    for i,j,s in children[2:]:
        start += f'  obtain ⟨p{j},p{j+1},v{j}⟩ := conditional (M := M) p{i} (br k) {red(s)}\n'
        start += f'  have c{j} := v{j}.mixed\n  have a{j+1} := c{j}.backArch k {red(s)} h{i}\n'
        start += f'  have h{j} := a{j+1}.hi\n'
    a.start(size)
    a.add('unitEq u0',e(0,1,-2))
    a.add('unitEq u1',e(0,3,-2 if is_hit else 1))
    u,v = size,size+2
    a.steps += [f'obtain ⟨x,⟨p{u},p{u+1},t{u}⟩,p{v},p{v+1},t{v}⟩ := ((v1.retain F{size}).and (v3.retain F{size})).exists',
                'let p15 : Ultrafilter X := pure x']
    a.copy(15,0,1,u,size,1)
    a.copy(15,0,3,v,size,-1,False)
    if is_hit:
        a.add('splitRed r u2',e(1,0,1),e(1,0,-1))
        a.prefix(13)
        a.steps += ['have xy := (t9.oldP p1 m9_1).trans u0',
                    'obtain ⟨y,⟨p13,p14,t13⟩,g⟩ := ((v5.retain F13).and (firstPureLate xy)).exists',
                    'let p16 : Ultrafilter X := pure y','have jxy := orderedJoint g']
        a.copy(16,1,5,13,13,1)
        a.steps += ['have w14 := t13.backWindow k']
        a.marks(14)
        a.joint(15,16,-2,'jxy')
        a.witness(17,15,16,1,1,'jxy')
        a.witness(18,15,16,1,-1,'jxy')
        a.witness(19,1,2,1,-1,'(a2.wl.revBlue k)')
        a.witness(20,1,6,1,-1,'(a6.wl.revBlue k)')
    else:
        a.add('one p5 p6 p7 p8 v5 v7',-e(1,5,2),-e(1,7,2))
        a.steps += ['have jx := orderedJoint ((t11.oldP p3 m11_3).trans u1)']
        a.witness(16,15,3,-1,1,'jx',None)
        a.witness(17,1,2,1,-1,'(a2.wl.revBlue k)')
        a.witness(18,3,10,1,1,'(a10.wl.revBlue k)')
        a.witness(19,3,10,1,-1,'(a10.wl.revBlue k)')
    for j in range(size,15,2):
        a.steps.append(f'have f{j} := h{j}.escapes {blue(side[j])}')
    a.finish(target,'Opposite conditional companions',theorem,name,start)



def reversed_sign():
    side = [2, -2, 0, 2, 0, 2, 0, -2, 0, -2, 0]
    children = [(0,1,-1),(1,3,1),(1,5,-1),(3,7,1)]
    returns = [(0,1,2,-1),(3,1,4,-1),(5,1,6,1),(3,7,8,1)]
    a = Late(side,returns,children,[],False,6)
    e = a.e
    theorem = """theorem mismatchConflict {X : Type*} {M : code.Rep X} {b d : ℕ}
    (k : Blue b) (r : Red d) {p0 p1 p2 : Ultrafilter X}
    (h0 : AtEnd M b p0) (v1 : Conditional M p0 p1 p2 b (3 - d))
    (u0 : first M p0 p1 = d) (u1 : first M p1 p0 = b) : False"""
    start = """  have c1 := v1.mixed
  have h1 := c1.lo
  have a2 := c1.arch h0
  obtain ⟨p3,p4,c3⟩ := mixed (M := M) p1 (br k) r
  obtain ⟨p5,p6,c5⟩ := mixed (M := M) p1 (br k) (rr r)
  have a4 := c3.backArch k r h1
  have a6 := c5.backArch k (rr r) h1
  have h3 := a4.hi
  have h5 := a6.hi
  obtain ⟨p7,p8,c7⟩ := mixed (M := M) p3 k r
  have h7 := c7.lo
  have a8 := c7.arch h3
"""
    a.start(9)
    a.add('unitEq u0',e(0,1,1))
    a.add('unitEq u1',e(1,0,2))
    a.steps += ['have g : ∀ᶠ x in p1, ∀ T ∈ F9, first M (pure x) T = first M p1 T := by',
                '  have m : ∀ᶠ x in p1, ∀ T ∈ F9.toFinset, first M (pure x) T = first M p1 T := by',
                '    apply (eventually_all_finset _).mpr',
                '    exact fun T _ ↦ (read M p1 T).mono fun _ e ↦ firstPureOfEventually e',
                '  simpa only [List.mem_toFinset] using m',
                'obtain ⟨x,t15,z⟩ := (g.and (read M p1 p0)).exists',
                'let p15 : Ultrafilter X := pure x',
                'have g15 := (firstPureOfEventually z).trans u1',
                'obtain ⟨y,⟨p9,p10,t9⟩,xy⟩ := ((v1.retain F9).and (firstPureLate g15)).exists',
                'let p16 : Ultrafilter X := pure y',
                'have jxy := orderedJoint xy']
    a.inherit(15,1,9,'t15')
    a.copy(16,0,1,9,9,-1)
    a.steps += ['have f9 := h9.escapes (br k)','have w10 := t9.window k']
    a.marks(10)
    a.joint(15,16,2,'jxy')
    a.witness(11,0,2,-1,1,'a2.hw','k')
    a.witness(12,6,1,-1,1,'a6.wl','k')
    a.witness(13,8,7,-1,-1,'a8.wl','k')
    a.witness(14,15,16,-1,-1,'jxy','k')
    a.finish(mismatch,'An ordered comparison reversing a conditional sign',theorem,
             'MismatchConflict',start)


if __name__ == '__main__':
    opposite(hit)
    opposite(sign)
    reversed_sign()
