/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossReturns

/-!
# Separation from the transfer and companion tests

The tests used are `marks`, `table` and `transfer` from the transfer
calculation, the parallel target test, the exclusion in `parallel/next.md`
and the two tests in `parallel/separated.md`. The ordinary witness step
of `parallel/blue.md` is proved here from the indicated table entries.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L W N V J T : Ultrafilter X}

theorem JointPath.reverseMixed (p : JointPath M H L W d b) (k : Blue b) (s : Red d) :
    JointPath M L H W (3 - d) (7 - b) := by
  obtain ⟨D,rfl,rfl,rfl,f⟩ := p
  exact JointPath.ofMaps D _ _ _ (f.mono fun _ t ↦
    ⟨rev s t.1,flip M k t.2.2,flip M k t.2.1⟩)

/-- An orientation in which the first endpoint has a red return mark. -/
structure FailedReturn (M : code.Rep X) (H L W : Ultrafilter X) (b d : ℕ) : Prop where
  sides : BlueSides M H L W b
  path : JointPath M H L W d b
  forward : first M H L = d
  backward : first M L H = 3 - d
  mark : first M H W = 3 - d
  failure : ¬ ∃ S, Separates M H L S b

/-- Information passed to the last two tests. -/
structure CompanionReturn (M : code.Rep X) (H L W N V : Ultrafilter X) (b d : ℕ) : Prop
    extends FailedReturn M H L W b d where
  other : first M L W = 7 - b
  sep : Separates M H N V b
  hn : first M H N = 3 - d
  nh : first M N H = d
  ln : first M L N = d
  nl : first M N L = 3 - d

structure SeparationTests (M : code.Rep X) : Prop where
  /-- rectangle/transfer.md, marks -/
  marks : ∀ {b d H L W N V}, Blue b → Red d → FailedReturn M H L W b d →
    Conditional M H N V b (3 - d) →
    first M L W = 7 - b ∧ first M L N = d ∧ first M N L = 3 - d
  /-- The seven entries used from the transfer table in the missed case. -/
  table : ∀ {b d H L W N V J T}, Blue b → Red d → FailedReturn M H L W b d →
    Conditional M H N V b (3 - d) → first M H N = 7 - b →
    Conditional M N J T (7 - b) (3 - d) →
    first M H V = d ∧ first M N V = 3 - d ∧ first M H T = d ∧
    first M J H = 3 - d ∧ first M H J = b ∧ first M N T = 7 - b ∧ first M J T = b
  /-- rectangle/transfer.md, transfer -/
  transfer : ∀ {b d H L W N V J T}, Blue b → Red d → FailedReturn M H L W b d →
    Conditional M H N V b (3 - d) → (¬ ∃ S, Separates M H N S b) →
    Conditional M N J T (7 - b) (3 - d) →
    first M J T = b ∧ first M N T = 7 - b ∧ first M J L = 7 - b ∧ first M L J = b
  /-- rectangle/parallel_target.md -/
  parallelTarget : ∀ {b d H Q W L V}, Blue b → Red d →
    BlueSides M H Q W b → first M H Q = d → Conditional M H L V b (3 - d) →
    first M H L = d → first M L H = d → first M H W = b ∧ first M Q W = 7 - b
  /-- parallel/next.md, with both exclusions from the parallel target test -/
  next : ∀ {b d H L W N V J T P S}, Blue b → Red d → FailedReturn M H L W b d →
    Conditional M H N V b (3 - d) → first M L W = 7 - b → first M L N = d →
    first M N L = 3 - d → first M H N = 3 - d → (¬ ∃ R, Separates M H N R b) →
    Conditional M N J T (7 - b) (3 - d) → Conditional M L P S (7 - b) d →
    first M J T = b → first M N T = 7 - b → first M J L = 7 - b → first M L J = b →
    (¬ (first M P L = 3 - d ∧ first M L P = 3 - d)) →
    (¬ (first M N H = d ∧ first M N J = d ∧ first M J N = d)) → False
  /-- parallel/separated.md, test 0 -/
  returnSigns : ∀ {b d H L W N V}, Blue b → Red d → CompanionReturn M H L W N V b d →
    first M W H = 3 - d ∧ first M W V = d
  /-- parallel/separated.md, test 1 -/
  returnHit : ∀ {b d H L W N V G}, Blue b → Red d → CompanionReturn M H L W N V b d →
    first M W H = 3 - d → first M W V = d → AtEnd M b G → first M G H = d →
    Red (first M H G)

private theorem commonSign {P Q R : Ultrafilter X} (r : Red d)
    (u : first M P Q = d) (v : first M P R = d) : ¬ Red (first M Q R) := by
  intro s
  have t := triangle M P Q R
  rw [u,v] at t
  have := (red_cycle r s r t).2
  omega

private theorem blueWitness (k : Blue b) (s : Red d) (h : AtEnd M b H)
    (hw : Joint M H V b) (free : Escapes V) (free' : Escapes T)
    (tv : first M T V = 7 - b)
    {U : Ultrafilter X} (u : AtEnd M (7 - b) U) (ut : first M U T = 7 - b)
    {x y : X} (xy : M.L x y = b) (xu : first M (pure x) U = 3 - d)
    (xv : first M (pure x) V = d) (xt : first M (pure x) T = d)
    (yh : first M (pure y) H = 3 - d) (yt : first M (pure y) T = b) : False := by
  obtain ⟨z,xz,zy⟩ := M.wit x y d d (by rcases s with rfl|rfl <;> decide)
    (by rcases s with rfl|rfl <;> decide)
    (by rw [xy]; rcases k with rfl|rfl <;> rcases s with rfl|rfl <;> decide)
  have xz' : first M (pure x) (pure z) = d := firstPureOfEventually xz
  have zy' : first M (pure z) (pure y) = d := firstPureOfEventually zy
  have yz' : first M (pure y) (pure z) = 3 - d := firstPureOfEventually (rev s zy)
  have zh := (h.colour (pure z)).resolve_left (commonSign (rr s) yz' yh)
  have zv : first M (pure z) V = b := by
    rcases mark_cases M (pure z) k free with r|r|r
    · exact (commonSign s xz' xv r).elim
    · exact r
    have t := hw.before (pure z)
    rw [zh,r] at t
    rcases k with rfl|rfl <;> contradiction
  have zt : first M (pure z) T = b := by
    rcases mark_cases M (pure z) k free' with r|r|r
    · exact (commonSign s xz' xt r).elim
    · exact r
    have t := triangle M (pure z) T V
    rw [r,tv,zv] at t
    rcases k with rfl|rfl <;> contradiction
  have zu := opposite_marks (br k) u (zt.trans (bd k).symm) ut
  have yu := opposite_marks (br k) u (yt.trans (bd k).symm) ut
  have t := triangle M (pure x) (pure z) U
  rw [xz',xu] at t
  have g := triangle M (pure z) (pure y) U
  rw [zy'] at g
  have := (red_cycle s zu (rr s) t).1
  have := (red_cycle s yu zu g).2
  omega

theorem SeparationTests.noMiss (t : SeparationTests M) (k : Blue b) (s : Red d)
    (a : FailedReturn M H L W b d) (c : Conditional M H N V b (3 - d)) :
    first M H N ≠ 7 - b := by
  classical
  intro miss
  obtain ⟨J,T,g⟩ := conditional (M := M) N (br k) (rr s)
  obtain ⟨hv,nv,ht,jh,hj,nt,jt⟩ := t.table k s a c miss g
  have free := c.mixed.escapes k a.sides.hi
  have free' := g.mixed.escapes (br k) c.mixed.lo
  have jv := g.mixed.below V (by rw [bd k]; exact (c.mixed.bounds k a.sides.hi).1) nv
  have tv : first M T V = 7 - b := by
    rcases mark_cases M T k free with e|e|e
    · exact (commonSign s ht hv e).elim
    · have f := g.mixed.wl.after V
      rw [e,jv] at f
      rcases k with rfl|rfl <;> contradiction
    exact e
  obtain ⟨x,U,_,u,_,xu,_,_,row⟩ := (c.late {J,T,V}).exists
  have jx := (row J (by simp)).1.trans hj
  have tx := (row T (by simp)).1.trans ht
  have vx := (row V (by simp)).1.trans hv
  have ut := (row T (by simp)).2.1.trans nt
  have xy : ∀ᶠ y in J, M.L x y = b := by
    have r : ∀ᶠ y in J, M.L x y = first M (pure x) J := read M (pure x) J
    rwa [jx] at r
  obtain ⟨y,xy,p,q⟩ := (xy.and ((read M J H).and (read M J T))).exists
  exact blueWitness k s a.sides.hi c.mixed.hw free free' tv u ut xy xu vx tx
    ((firstPureOfEventually p).trans jh) ((firstPureOfEventually q).trans jt)

theorem SeparationTests.nextSeparated (t : SeparationTests M) (k : Blue b) (s : Red d)
    (a : FailedReturn M H L W b d) (c : Conditional M H N V b (3 - d))
    (other : first M L W = 7 - b) (ln : first M L N = d)
    (nl : first M N L = 3 - d) (hn : first M H N = 3 - d) :
    ∃ S, Separates M H N S b := by
  by_contra no
  obtain ⟨J,T,j⟩ := conditional (M := M) N (br k) (rr s)
  obtain ⟨P,S,p⟩ := conditional (M := M) L (br k) s
  obtain ⟨jt,nt,jl,lj⟩ := t.transfer k s a c no j
  refine t.next k s a c other ln nl hn no j p jt nt jl lj ?_ ?_
  · rintro ⟨pl,lp⟩
    have u : Conditional M L P S (7 - b) (3 - (3 - d)) := by rwa [rd s]
    obtain ⟨lw,hw⟩ := t.parallelTarget (br k) (rr s) (a.sides.swap k) a.backward u lp pl
    exact a.failure ⟨W,a.sides.hi,a.sides.lo,a.sides.free k,hw.trans (bd k),lw⟩
  · rintro ⟨nh,nj,jn⟩
    have v : BlueSides M H N V b := ⟨a.sides.hi,c.mixed.lo,c.mixed.hw,c.mixed.wl⟩
    obtain ⟨nv,hv⟩ := t.parallelTarget (br k) s (v.swap k) nh j nj jn
    exact no ⟨V,v.hi,v.lo,v.free k,hv.trans (bd k),nv⟩

theorem SeparationTests.companion (t : SeparationTests M) (k : Blue b) (s : Red d)
    (a : FailedReturn M H L W b d) (c : Conditional M H N V b (3 - d)) :
    ∃ S, CompanionReturn M H L W N S b d := by
  obtain ⟨other,ln,nl⟩ := t.marks k s a c
  have hit := (c.mixed.lo.colour H).resolve_right (t.noMiss k s a c)
  have f := triangle M H L N
  rw [a.forward,ln] at f
  have hn := (red_cycle s s hit f).2
  obtain ⟨S,p⟩ := t.nextSeparated k s a c other ln nl hn
  have r := (p.hits k).2
  have g := triangle M N H L
  rw [a.forward,nl] at g
  exact ⟨S,a,other,p,hn,(red_cycle r s (rr s) g).1,ln,nl⟩

theorem SeparationTests.noFailure (t : SeparationTests M) (k : Blue b) (s : Red d)
    (a : FailedReturn M H L W b d) : False := by
  obtain ⟨N,V,c⟩ := conditional (M := M) H k (rr s)
  obtain ⟨S,f⟩ := t.companion k s a c
  obtain ⟨wh,ws⟩ := t.returnSigns k s f
  obtain ⟨G,U,m⟩ := mixed (M := M) W (br k) s
  have sl := (separate M N S).reverse
  rw [f.sep.right,show code.conv (7 - b) = b by rcases k with rfl|rfl <;> decide] at sl
  have gs := m.below S (by rw [bd k]; exact upperBound k c.mixed.lo sl) ws
  have r := opposite_marks k a.sides.hi gs f.sep.left
  have g := m.hl.after H
  rw [wh] at g
  have gh := (red_cycle s r (rr s) g).1.symm
  have u := t.returnHit k s f wh ws (by rw [← bd k]; exact m.lo) gh
  have y := m.hl.before H
  rw [a.mark] at y
  have := (red_cycle (rr s) s u y).1
  omega

/-- Separate a reciprocal pair in either orientation. Equal signs are
handled directly. With opposite signs either endpoint may carry the
red mark, so the second branch reverses both colours. -/
theorem SeparationTests.separated (t : SeparationTests M) : ReciprocalSeparation M := by
  intro b H L k h l s r
  obtain ⟨W,pth⟩ := (separate M H L).path (b := b) (by rcases k with rfl|rfl <;> decide)
    (by rcases s with u|u <;> rw [u] <;> rcases k with rfl|rfl <;> decide)
  have w : BlueSides M H L W b := ⟨h,l,pth.sides.2.1,pth.sides.2.2⟩
  by_cases eq : first M L H = first M H L
  · exact ⟨_,w.equal k s rfl eq⟩
  have back : first M L H = 3 - first M H L := by unfold Red at s r; omega
  by_contra bad
  rcases w.left k s with p|p
  · rcases (w.swap k).left (br k) r with q|q
    · exact bad ⟨W,h,l,w.free k,p,q⟩
    have other : ¬ ∃ S, Separates M L H S (7 - b) := by
      rintro ⟨S,u⟩
      exact bad ⟨S,h,l,u.free,u.right.trans (bd k),u.left⟩
    exact t.noFailure (br k) r ⟨w.swap k,by rw [back]; exact pth.reverseMixed k s,
      rfl,by rw [back,rd s],q,other⟩
  exact t.noFailure k s ⟨w,pth,rfl,back,p,bad⟩

end RACatalog.S0N2.RA79.PairSamples
