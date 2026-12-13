/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Opposite

/-!
# Extreme leaves in a limiting wall of 79₈₃

When the three classes have no nesting and only finitely many edges
join centres, a centre with arbitrarily high leaves has no blue
successor of finite degree in the wall. There are finitely many such
centres. If each pair has only finitely many common wall neighbours
and no two centres are adjacent, there is at most one such centre.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

/-- All points of infinite internal red degree in A. -/
def Centres {X : Type*} (M : code.Rep X) (A : X → Prop) : Set X :=
  {x | A x ∧ ¬ SparseAt M A x}

/-- Centres with at least one other centre as a red neighbour. -/
def LinkedCentres {X : Type*} (M : code.Rep X) (A : X → Prop) : Set X :=
  {x | x ∈ Centres M A ∧ ∃ y ∈ Centres M A, Red (M.L x y)}

namespace Frame

variable {X : Type*} {M : code.Rep X} (P : Frame M)

/-- The wall contains arbitrarily high neighbours of this point. -/
def HighLeaves (p : X) :=
  P.W p ∧ ∀ F : Finset X, ∃ h, P.W h ∧ Red (M.L p h) ∧
    ∀ t ∈ F, Red (M.L t h) ∨ M.L t h = 3

/-- The wall contains arbitrarily low neighbours of this point. -/
def LowLeaves (p : X) :=
  P.W p ∧ ∀ F : Finset X, ∃ l, P.W l ∧ Red (M.L p l) ∧
    ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4

/-- No two wall points have infinitely many common wall neighbours,
no two wall points of infinite degree are adjacent, and neither blue
side admits nesting. -/
structure SparseFrame : Prop where
  few : ThinPairs M P.W
  separated : ∀ x y, P.W x → P.W y → Red (M.L x y) → SparseAt M P.W x ∨ SparseAt M P.W y
  lower : ¬ NestedIn M P.forward.L
  upper : ¬ NestedIn M P.forward.H

theorem reflectedSparse (s : P.SparseFrame) : (BlueDual.reflect P).SparseFrame :=
  ⟨by simpa only [ThinPairs,BlueDual.reflect,BlueDual.dual,BlueDual.red] using s.few,
   by simpa only [SparseAt,BlueDual.reflect,BlueDual.dual,BlueDual.red] using s.separated,
   mt (BlueDual.nestedLow P).mp s.upper,mt (BlueDual.nestedHigh P).mp s.lower⟩

/-- Only finitely many wall points occur on edges joining two centres,
and none of the three classes admits nesting. -/
structure FiniteLinks : Prop where
  links : (LinkedCentres M P.W).Finite
  lower : ¬ NestedIn M P.forward.L
  upper : ¬ NestedIn M P.forward.H
  wall : ¬ NestedIn M P.W

theorem reflectedFiniteLinks (s : P.FiniteLinks) : (BlueDual.reflect P).FiniteLinks :=
  ⟨by simpa only [LinkedCentres,Centres,SparseAt,BlueDual.reflect,BlueDual.dual,BlueDual.red]
       using s.links,
   mt (BlueDual.nestedLow P).mp s.upper,mt (BlueDual.nestedHigh P).mp s.lower,
   by simpa only [NestedIn,RichIn,BlueDual.reflect,BlueDual.dual,BlueDual.red] using s.wall⟩

theorem sparseFiniteLinks (s : P.SparseFrame) : P.FiniteLinks := by
  classical
  refine ⟨Set.finite_empty.subset ?_,s.lower,s.upper,?_⟩
  · rintro x ⟨⟨wx,ix⟩,y,⟨wy,iy⟩,xy⟩
    exact (iy ((s.separated _ _ wx wy xy).resolve_left ix)).elim
  rintro ⟨T,sub,inf,many⟩
  obtain ⟨p,tp⟩ := inf.nonempty
  obtain ⟨q,tq,ne⟩ := inf.exists_notMem_finset {p}
  have fin := s.few q p (sub q tq) (sub p tp) (fun e ↦ ne (by simp [e]))
  obtain ⟨u,out,wu,r⟩ := many (insert p (insert q fin.toFinset))
  exact out (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (fin.mem_toFinset.mpr ⟨wu,r q (by simp) tq,r p (by simp) tp⟩)))

private theorem highDegree {p} (hp : P.HighLeaves p) : ¬ SparseAt M P.W p := by
  classical
  intro fin
  unfold SparseAt at fin
  obtain ⟨h,wh,ph,top⟩ := hp.2 fin.toFinset
  have := top h (fin.mem_toFinset.mpr ⟨wh,ph⟩)
  rw [M.L_self] at this
  unfold Red at this
  omega

private theorem highSparse (s : P.FiniteLinks) {p} (hp : P.HighLeaves p) (F : Finset X) :
    ∃ y, P.W y ∧ Red (M.L p y) ∧ SparseAt M P.W y ∧
      ∀ t ∈ F, Red (M.L t y) ∨ M.L t y = 3 := by
  classical
  obtain ⟨y,wy,py,hi⟩ := hp.2 (F ∪ s.links.toFinset)
  refine ⟨y,wy,py,?_,fun _ e ↦ hi _ (Finset.mem_union_left _ e)⟩
  by_contra iy
  have bad := hi y (Finset.mem_union_right _ (s.links.mem_toFinset.mpr
    ⟨⟨wy,iy⟩,p,⟨hp.1,P.highDegree hp⟩,reverseRed M py⟩))
  rw [M.L_self] at bad
  unfold Red at bad
  omega

theorem finiteNeighbour (sparse : P.SparseFrame) {p h}
    (wp : P.W p) (ip : ¬ SparseAt M P.W p) (wh : P.W h) (ph : Red (M.L p h)) :
    SparseAt M P.W h :=
  (sparse.separated _ _ wp wh ph).resolve_left ip

private theorem bothWalls (Q : Frame M)
    (small : Set.Finite {x | P.forward.L x ∧ Q.forward.L x}) (x d) (rd : Red d) :
    Set.Infinite {y | M.L x y = d ∧ (P.W y ∨ Q.W y)} := by
  let R (i : Bool) := if i then P.forward else Q.forward
  have s : Set.Finite {t | ∀ i, (R i).L t} :=
    small.subset (fun _ h ↦ ⟨h true,h false⟩)
  apply (wallUnion M R s x rd).mono
  rintro t ⟨xt,i,w⟩
  cases i
  · exact ⟨xt,.inr w⟩
  · exact ⟨xt,.inl w⟩

private theorem sharedSign (Q : Frame M)
    (small : Set.Finite {x | P.forward.L x ∧ Q.forward.L x})
    {p h} (wp : P.W p) (qp : Q.W p) (wh : P.W h) (ph : Red (M.L p h)) :
    ∀ z, Q.W z → M.L p z ≠ M.L p h := by
  obtain ⟨d,e,_,_,ne,_,_,a,b⟩ := oppositeStars M P.wall Q.wall (P.bothWalls Q small) wp qp
  intro z qz eq
  exact ne ((a _ wh ph).symm.trans (eq.symm.trans (b _ qz (eq.symm ▸ ph))))

/-- In a return from a high leaf, a sufficiently accurate middle
column cannot have the same centre in its wall. The contact lemma
would give the same internal sign in both walls. -/
theorem noSparseSuccessor (sparse : P.FiniteLinks) {p q} (hp : P.HighLeaves p)
    (_wq : P.W q) (sq : SparseAt M P.W q) (pq : M.L p q = 3) : False := by
  classical
  have : Nonempty X := ⟨p⟩
  have pick (T : Finset X) : ∃ l h w, Return M T l h w ∧ P.forward.L l ∧
      P.W h ∧ Red (M.L p h) ∧ ¬ Red (M.L p l) ∧ ¬ Red (M.L q h) := by
    have fin := sq
    unfold SparseAt at fin
    obtain ⟨h,wh,ph,sh,hi⟩ := P.highSparse sparse hp (T ∪ fin.toFinset)
    have r := reverseRed M ph
    obtain ⟨l,ll,hl,lo⟩ := P.forward.lowSign sh r T
    have edge : Red (M.L h l) := hl.symm ▸ r
    obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) edge
    refine ⟨l,h,w,⟨reverseRed M edge,hw,wl,lo,fun t e ↦ hi t (Finset.mem_union_left _ e)⟩,
      ll,wh,ph,comparable M r rfl hl,fun qh ↦ ?_⟩
    have := hi h (Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨wh,qh⟩))
    rw [M.L_self] at this
    unfold Red at this
    omega
  choose l h w ret old wh ph pl qh using pick
  obtain ⟨Q,hit⟩ := frameOfReturns M l h w ret
  have small : Set.Finite {x | P.forward.L x ∧ Q.forward.L x} := by
    apply thinMeet M sparse.lower
    intro T
    obtain ⟨D,s,e⟩ := hit T
    refine ⟨_,fun t ↦ ?_,old D,fun x fx a ↦ ((ret D).sides (s fx)).1 ((e _ fx).trans a)⟩
    have := (ret D).low _ (s t)
    rw [M.L_self] at this
    unfold Red at this
    omega
  obtain ⟨G,s,t⟩ := roleContacts M {p,q}
  obtain ⟨D,sub,eq⟩ := hit G
  have pg := s (show p ∈ ({p,q} : Finset X) by simp)
  have qg := s (show q ∈ ({p,q} : Finset X) by simp)
  have r : Return M G (l D) (h D) (w D) :=
    ⟨(ret D).edge,(ret D).up,(ret D).down,fun _ e ↦ (ret D).low _ (sub e),
      fun _ e ↦ (ret D).high _ (sub e)⟩
  have np : ¬ Q.W p := by
    intro qp
    obtain ⟨z,gz,pz,zw⟩ := ((t _ _ _ r p (by simp)).2.1 (ph D)).2
    have wz : Q.W z := by
      rw [eq _ gz] at zw
      rcases Q.forward.cover z with a | a | a
      · change Q.f z = 3 at a
        unfold Red at zw
        omega
      · change Q.f z = 4 at a
        unfold Red at zw
        omega
      · exact a
    exact P.sharedSign Q small hp.1 qp (wh D) (ph D) z wz pz
  have nq : ¬ Q.W q := by
    intro u
    obtain ⟨a,ra,m⟩ := Q.wall q u
    apply P.bothWalls Q small q a ra
    apply Set.Finite.subset sq
    rintro y ⟨qy,wy⟩
    exact ⟨wy.resolve_right (fun b ↦ m _ b qy),qy.symm ▸ ra⟩
  have up := ((Q.forward.cover p).resolve_left fun a ↦
    pl D ((r.sides pg).1 ((eq _ pg).trans a))).resolve_right np
  have down := (Q.forward.cover q).resolve_right fun a ↦
    qh D ((r.sides qg).2 ((eq _ qg).trans (a.resolve_right nq)))
  exact Q.forward.cut _ _ up down pq

theorem highFinite (s : P.FiniteLinks) : Set.Finite {p | P.HighLeaves p} := by
  classical
  by_contra inf
  obtain ⟨q,hq⟩ := Set.Infinite.nonempty inf
  apply s.wall
  refine ⟨P.HighLeaves,fun _ a ↦ a.1,inf,fun F ↦ ?_⟩
  obtain ⟨h,wh,_,sh,hi⟩ := P.highSparse s hq F
  refine ⟨h,fun e ↦ ?_,wh,fun p fp hp ↦ (hi p fp).resolve_right
    (P.noSparseSuccessor s hp wh sh)⟩
  have := hi h e
  rw [M.L_self] at this
  unfold Red at this
  omega

theorem highUnique (sparse : P.SparseFrame) : Set.Subsingleton {p | P.HighLeaves p} := by
  classical
  intro p hp q hq
  by_contra ne
  have fin := sparse.few p q hp.1 hq.1 ne
  obtain ⟨h,wh,qh,hi⟩ := hq.2 (insert p fin.toFinset)
  have sh := P.finiteNeighbour sparse hq.1 (P.highDegree hq) wh qh
  rcases hi p (by simp) with ph | ph
  · have := hi h (Finset.mem_insert_of_mem (fin.mem_toFinset.mpr ⟨wh,ph,qh⟩))
    rw [M.L_self] at this
    unfold Red at this
    omega
  · exact P.noSparseSuccessor (P.sparseFiniteLinks sparse) hp wh sh ph

theorem dualHigh (p : X) : (BlueDual.reflect P).HighLeaves p ↔ P.LowLeaves p := by
  have sw (i) : BlueDual.swap i = 3 ↔ i = 4 := by unfold BlueDual.swap; split_ifs <;> omega
  simp only [HighLeaves,LowLeaves,BlueDual.reflect,BlueDual.dual,BlueDual.red,sw]

theorem dualLow (p : X) : (BlueDual.reflect P).LowLeaves p ↔ P.HighLeaves p := by
  have sw (i) : BlueDual.swap i = 4 ↔ i = 3 := by unfold BlueDual.swap; split_ifs <;> omega
  simp only [HighLeaves,LowLeaves,BlueDual.reflect,BlueDual.dual,BlueDual.red,sw]

theorem lowFinite (s : P.FiniteLinks) : Set.Finite {p | P.LowLeaves p} :=
  ((BlueDual.reflect P).highFinite (P.reflectedFiniteLinks s)).subset
    fun p a ↦ (P.dualHigh p).mpr a

theorem lowUnique (sparse : P.SparseFrame) : Set.Subsingleton {p | P.LowLeaves p} :=
  fun p a q b ↦ (BlueDual.reflect P).highUnique (P.reflectedSparse sparse)
    ((P.dualHigh p).mpr a) ((P.dualHigh q).mpr b)

private theorem dualBlue {u v : X} (uv : M.L u v = 3) :
    (BlueDual.dual M).L v u = 3 := by
  change BlueDual.swap (M.L v u) = 3
  rw [flip M (.inl rfl) uv]
  rfl

theorem noSparsePredecessor (sparse : P.FiniteLinks) {p q} (hp : P.LowLeaves p)
    (wq : P.W q) (sq : SparseAt M P.W q) (qp : M.L q p = 3) : False :=
  (BlueDual.reflect P).noSparseSuccessor (P.reflectedFiniteLinks sparse)
    ((P.dualHigh p).mpr hp) wq ((BlueDual.sparse P q).mpr sq) (dualBlue qp)

/-- At a wall point the internal sign can be realized arbitrarily
low without using the upper side. -/
def LowAvailable :=
  ∀ p y, P.W p → P.W y → Red (M.L p y) → ∀ F : Finset X,
    ∃ l, (P.forward.L l ∨ P.W l) ∧ M.L p l = M.L p y ∧
      ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4

/-- At a wall point the internal sign can be realized arbitrarily
high without using the lower side. -/
def HighAvailable :=
  ∀ p y, P.W p → P.W y → Red (M.L p y) → ∀ F : Finset X,
    ∃ h, (P.forward.H h ∨ P.W h) ∧ M.L p h = M.L p y ∧
      ∀ t ∈ F, Red (M.L t h) ∨ M.L t h = 3

theorem dualAvailableLow : (BlueDual.reflect P).LowAvailable ↔ P.HighAvailable := by
  have sw (i) : BlueDual.swap i = 4 ↔ i = 3 := by unfold BlueDual.swap; split_ifs <;> omega
  have inj : Function.Injective BlueDual.swap :=
    fun a b e ↦ (BlueDual.invol _).symm.trans ((congrArg BlueDual.swap e).trans (BlueDual.invol _))
  simp only [LowAvailable,HighAvailable,BlueDual.low]
  simp only [BlueDual.reflect,BlueDual.dual,
    BlueDual.red,sw,inj.eq_iff]

theorem dualAvailableHigh : (BlueDual.reflect P).HighAvailable ↔ P.LowAvailable := by
  have sw (i) : BlueDual.swap i = 3 ↔ i = 4 := by unfold BlueDual.swap; split_ifs <;> omega
  have hi (x) : (BlueDual.reflect P).forward.H x ↔ P.forward.L x := by
    change BlueDual.swap (P.f x) = 4 ↔ P.f x = 3
    unfold BlueDual.swap
    split_ifs <;> omega
  have inj : Function.Injective BlueDual.swap :=
    fun a b e ↦ (BlueDual.invol _).symm.trans ((congrArg BlueDual.swap e).trans (BlueDual.invol _))
  simp only [LowAvailable,HighAvailable,hi]
  simp only [BlueDual.reflect,BlueDual.dual,
    BlueDual.red,sw,inj.eq_iff]

theorem availableOfFull (full : FullInto M P.W P.forward.L) : P.LowAvailable := by
  classical
  intro p y wp _ py F
  obtain ⟨a,la,pa⟩ := full p wp _ py
  obtain ⟨l,pl,lo⟩ := extreme M py (.inr rfl) p (insert a F)
  have al := (lo a (by simp)).resolve_left (comparable M py pa pl)
  have nh := fun h ↦ P.forward.cut _ _ h la (flip M (.inr rfl) al)
  exact ⟨l,(P.forward.cover l).imp_right (fun t ↦ t.resolve_left nh),pl,
    fun t e ↦ lo _ (Finset.mem_insert_of_mem e)⟩

theorem availableOfFullHigh (full : FullInto M P.W P.forward.H) : P.HighAvailable := by
  apply P.dualAvailableLow.mp
  apply (BlueDual.reflect P).availableOfFull
  intro x wx d rd
  obtain ⟨y,hy,xy⟩ := full x wx d rd
  exact ⟨y,(BlueDual.low P y).mpr hy,(congrArg BlueDual.swap xy).trans (BlueDual.fixed rd)⟩

/-- A red shortcut ending in a sparse point forces arbitrarily low
leaves at its first point, provided the middle is sparse too. -/
theorem lowOfPath (sparse : P.FiniteLinks) (low : P.LowAvailable) {p y z}
    (wp : P.W p) (wz : P.W z) (sy : SparseAt M P.W y) (sz : SparseAt M P.W z)
    (py : M.L p y = 3) (yz : M.L y z = 3) (pz : Red (M.L p z)) : P.LowLeaves p := by
  classical
  have thin := sparse.lower
  obtain ⟨Q,lz,skip,avoid,r⟩ := P.separateSign thin sz (reverseRed M pz)
  have small := thinMeet M thin r
  have qp : Q.W p := by
    apply ((Q.forward.cover p).resolve_left (avoid p rfl)).resolve_left
    intro hp
    rcases Q.forward.cover y with l | h | w
    · exact Q.forward.cut _ _ hp l py
    · exact Q.forward.cut _ _ h lz yz
    · exact skip y sy w
  obtain ⟨E,e⟩ := Q.forward.control pz (P.sharedSign Q small wp qp wz pz)
  refine ⟨wp,fun F ↦ ?_⟩
  obtain ⟨l,ll,pl,lo⟩ := low p z wp wz pz (F ∪ E ∪ small.toFinset)
  have ql := ((e l pl).1 (fun t h ↦ lo _ (by simp [h]))).1
  have wl : P.W l := by
    apply ll.resolve_left
    intro a
    have := lo l (Finset.mem_union_right _ (small.mem_toFinset.mpr ⟨a,ql⟩))
    rw [M.L_self] at this
    unfold Red at this
    omega
  exact ⟨l,wl,pl.symm ▸ pz,fun t e ↦ lo _ (by simp [e])⟩

theorem highOfPath (sparse : P.FiniteLinks) (high : P.HighAvailable) {p y z}
    (wp : P.W p) (wz : P.W z) (sy : SparseAt M P.W y) (sz : SparseAt M P.W z)
    (zy : M.L z y = 3) (yp : M.L y p = 3) (zp : Red (M.L z p)) : P.HighLeaves p :=
  (P.dualLow p).mp ((BlueDual.reflect P).lowOfPath (P.reflectedFiniteLinks sparse)
    (P.dualAvailableLow.mpr high) wp wz ((BlueDual.sparse P y).mpr sy)
    ((BlueDual.sparse P z).mpr sz) (dualBlue yp) (dualBlue zy)
    ((BlueDual.red _).mpr (reverseRed M zp)))

/-- Through any finite-degree point with lower anchors, a path can
be chosen avoiding every centre with arbitrarily low leaves at once. -/
theorem highAfter (s : P.FiniteLinks) (low : P.LowAvailable) (high : P.HighAvailable)
    {y} (sy : SparseAt M P.W y) (below : ∀ F : Finset X, ∃ l, P.forward.L l ∧ M.L l y = 3 ∧
      ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4) :
    ∃ z, P.HighLeaves z ∧ M.L y z = 3 := by
  classical
  have fin := (P.lowFinite s).union s.links
  obtain ⟨x,z,wx,out,wz,xy,yz,xz⟩ := P.wallPath s.lower sy below fin.toFinset
  have sx : SparseAt M P.W x := by
    by_contra ix
    have sz : SparseAt M P.W z := Classical.byContradiction fun iz ↦
      out (fin.mem_toFinset.mpr (.inr ⟨⟨wx,ix⟩,z,⟨wz,iz⟩,xz⟩))
    exact out (fin.mem_toFinset.mpr (.inl (P.lowOfPath s low wx wz sy sz xy yz xz)))
  exact ⟨z,P.highOfPath s high wz wx sy sx xy yz xz,yz⟩

private theorem anchorOfNotLow (low : P.LowAvailable) {p y} (wp : P.W p)
    (np : ¬ P.LowLeaves p) (wy : P.W y) (py : Red (M.L p y)) :
    ∀ F : Finset X, ∃ l, P.forward.L l ∧ M.L l y = 3 ∧
        ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4 := by
  classical
  have lim : ¬ ∀ F : Finset X, ∃ l, P.W l ∧ Red (M.L p l) ∧
      ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4 := fun a ↦ np ⟨wp,a⟩
  push Not at lim
  obtain ⟨G,fail⟩ := lim
  have below (F : Finset X) : ∃ l, P.forward.L l ∧ M.L l y = 3 ∧
      ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4 := by
    obtain ⟨l,a,pl,lo⟩ := low p y wp wy py (insert y (F ∪ G))
    have ll : P.forward.L l := by
      apply a.resolve_right
      intro wl
      obtain ⟨t,gt,n,b⟩ := fail l wl (pl.symm ▸ py)
      exact b ((lo t (by simp [gt])).resolve_left n)
    have yl := (lo y (by simp)).resolve_left (comparable M py rfl pl)
    exact ⟨l,ll,flip M (.inr rfl) yl,fun t e ↦ lo _ (by simp [e])⟩
  exact below

/-- Any centre lacking arbitrarily low leaves has a *different* centre
with arbitrarily high leaves. Use a leaf of the original centre as the
middle of a wall path. Its first point can avoid the low centres. -/
theorem highAway (sparse : P.SparseFrame) (low : P.LowAvailable)
    (high : P.HighAvailable) {p : X} (wp : P.W p)
    (ip : ¬ SparseAt M P.W p) (np : ¬ P.LowLeaves p) :
    ∃ z, P.HighLeaves z ∧ z ≠ p := by
  classical
  have inf : Set.Infinite {t | P.W t ∧ Red (M.L p t)} := ip
  obtain ⟨y,wy,py⟩ := inf.nonempty
  have sy := P.finiteNeighbour sparse wp ip wy py
  obtain ⟨z,hz,yz⟩ := P.highAfter (P.sparseFiniteLinks sparse) low high sy
    (P.anchorOfNotLow low wp np wy py)
  refine ⟨z,hz,fun eq ↦ ?_⟩
  have yp := reverseRed M py
  rw [eq] at yz
  unfold Red at yp
  omega

theorem highNotLow (sparse : P.SparseFrame) {p : X} (hp : P.HighLeaves p) :
    ¬ P.LowLeaves p := by
  intro lp
  obtain ⟨q,wq,ne,iq⟩ := P.centreAwayOfThin sparse.lower sparse.upper p
  classical
  have fin := sparse.few q p wq hp.1 ne
  obtain ⟨u,⟨wu,qu⟩,out⟩ := iq.exists_notMem_finset fin.toFinset
  have su := P.finiteNeighbour sparse wq iq wu qu
  have nr : ¬ Red (M.L p u) := fun pu ↦ out (fin.mem_toFinset.mpr ⟨wu,qu,pu⟩)
  have nz : M.L p u ≠ 0 := fun e ↦ P.highDegree hp ((M.eq_zero_iff p u).mp e ▸ su)
  have b : M.L p u < 5 := M.lt _ _
  have a : M.L p u = 3 ∨ M.L p u = 4 := by unfold Red at nr; omega
  rcases a with h | h
  · exact P.noSparseSuccessor (P.sparseFiniteLinks sparse) hp wu su h
  · exact P.noSparsePredecessor (P.sparseFiniteLinks sparse) lp wu su (flip M (.inr rfl) h)

/-- A frame cannot realize every internal sign arbitrarily far out
on both of the corresponding sides, even allowing wall contacts. -/
theorem noBothAvailable [Nonempty X] (sparse : P.SparseFrame)
    (low : P.LowAvailable) (high : P.HighAvailable) : False := by
  obtain ⟨a,wa,ia⟩ := P.infiniteDegreeOfThin sparse.lower
  have first : ∃ p, P.W p ∧ ¬ SparseAt M P.W p ∧ ¬ P.LowLeaves p := by
    by_cases la : P.LowLeaves a
    · obtain ⟨b,wb,ne,ib⟩ := P.centreAwayOfThin sparse.lower sparse.upper a
      exact ⟨b,wb,ib,fun lb ↦ ne (P.lowUnique sparse lb la)⟩
    · exact ⟨a,wa,ia,la⟩
  obtain ⟨p,wp,ip,np⟩ := first
  obtain ⟨q,hq,_⟩ := P.highAway sparse low high wp ip np
  obtain ⟨r,hr,ne⟩ := P.highAway sparse low high hq.1 (P.highDegree hq) (P.highNotLow sparse hq)
  exact ne (P.highUnique sparse hr hq)

/-- Any high centre is also low. Otherwise a high leaf common to
all the finitely many high centres has lower anchors. The path through
that leaf would end in a high centre blue to it. -/
theorem lowOfHigh (s : P.FiniteLinks) (low : P.LowAvailable) (high : P.HighAvailable)
    {p} (hp : P.HighLeaves p) : P.LowLeaves p := by
  classical
  by_contra np
  have fin := P.highFinite s
  obtain ⟨y,wy,py,sy,hi⟩ := P.highSparse s hp fin.toFinset
  obtain ⟨z,hz,yz⟩ := P.highAfter s low high sy (P.anchorOfNotLow low hp.1 np wy py)
  have := hi z (fin.mem_toFinset.mpr hz)
  have := flip M (.inl rfl) yz
  unfold Red at *
  omega

theorem noLowerAnchors (s : P.FiniteLinks) (low : P.LowAvailable) (high : P.HighAvailable)
    {y} (wy : P.W y) (sy : SparseAt M P.W y) :
    ¬ ∀ F : Finset X, ∃ l, P.forward.L l ∧ M.L l y = 3 ∧
      ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4 := by
  intro below
  obtain ⟨z,hz,yz⟩ := P.highAfter s low high sy below
  exact P.noSparsePredecessor s (P.lowOfHigh s low high hz) wy sy yz

theorem lowOfCentre (s : P.FiniteLinks) (low : P.LowAvailable) (high : P.HighAvailable)
    {p} (wp : P.W p) (ip : ¬ SparseAt M P.W p) : P.LowLeaves p := by
  by_contra np
  have inf : Set.Infinite {t | P.W t ∧ Red (M.L p t)} := ip
  obtain ⟨y,⟨wy,py⟩,out⟩ := (inf.sdiff s.links).nonempty
  have sy : SparseAt M P.W y := Classical.byContradiction fun iy ↦
    out ⟨⟨wy,iy⟩,p,⟨wp,ip⟩,reverseRed M py⟩
  exact P.noLowerAnchors s low high wy sy (P.anchorOfNotLow low wp np wy py)

theorem highOfCentre (s : P.FiniteLinks) (low : P.LowAvailable) (high : P.HighAvailable)
    {p} (wp : P.W p) (ip : ¬ SparseAt M P.W p) : P.HighLeaves p :=
  (P.dualLow p).mp ((BlueDual.reflect P).lowOfCentre (P.reflectedFiniteLinks s)
    (P.dualAvailableLow.mpr high) (P.dualAvailableHigh.mpr low)
    wp (mt (BlueDual.sparse P p).mp ip))

/-- All wall points of infinite internal degree together form a finite
set. Each is red to every point of finite internal degree. -/
theorem completeWall (s : P.FiniteLinks) (low : P.LowAvailable) (high : P.HighAvailable) :
    Set.Finite {p | P.W p ∧ ¬ SparseAt M P.W p} ∧
    ∀ p y, P.W p → ¬ SparseAt M P.W p → P.W y → SparseAt M P.W y → Red (M.L p y) := by
  refine ⟨(P.highFinite s).subset fun _ t ↦ P.highOfCentre s low high t.1 t.2,?_⟩
  intro p y wp ip wy sy
  have nz : M.L p y ≠ 0 := fun e ↦ ip ((M.eq_zero_iff p y).mp e ▸ sy)
  have n3 : M.L p y ≠ 3 := P.noSparseSuccessor s (P.highOfCentre s low high wp ip) wy sy
  have n4 : M.L p y ≠ 4 := fun e ↦
    P.noSparsePredecessor s (P.lowOfCentre s low high wp ip) wy sy (flip M (.inr rfl) e)
  have b : M.L p y < 5 := M.lt _ _
  unfold Red
  omega

/-- A single finite test rules out all blue exits from a sufficiently
low point of the lower side to any finite-degree wall point. -/
theorem noSparseExits [Nonempty X] (s : P.FiniteLinks) (low : P.LowAvailable)
    (high : P.HighAvailable) :
    ∃ F : Finset X, ∀ l, P.forward.L l → (∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4) →
      ∀ y, P.W y → SparseAt M P.W y → M.L l y ≠ 3 := by
  classical
  by_contra! below
  obtain ⟨fin,all⟩ := P.completeWall s low high
  obtain ⟨p,wp,ip⟩ := P.infiniteDegreeOfThin s.lower
  have sparsePair {t y} (wt : P.W t) (wy : P.W y) (st : SparseAt M P.W t)
      (sy : SparseAt M P.W y) : ¬ Red (M.L t y) := by
    have pt := all _ _ wp ip wt st
    have py := all _ _ wp ip wy sy
    obtain ⟨d,rd,miss⟩ := P.wall p wp
    have := miss t wt
    have := miss y wy
    apply comparable M pt rfl
    unfold Red at rd pt py
    omega
  let R := P.forward
  have inward (F : Finset X) :
      ∃ l h w, Return M F l h w ∧ P.forward.L l ∧ P.W h ∧ P.forward.L w := by
    obtain ⟨l,ll,lo,y,wy,sy,ly⟩ := below (F ∪ fin.toFinset)
    have early (t) (wt : P.W t) (tl : M.L t l = 3) : M.L t y = 3 := by
      apply step M (.inl rfl) tl ly
      intro ty
      have := lo t (Finset.mem_union_right _ (fin.mem_toFinset.mpr
        ⟨wt,fun st ↦ sparsePair wt wy st sy ty⟩))
      unfold Red at this
      omega
    obtain ⟨d,rd,miss⟩ := R.low _ ll
    obtain ⟨z,lz,yz⟩ := mixed M (.inl rfl) ly rd
    have wz : P.W z := by
      rcases R.cover z with a | a | a
      · exact (miss _ a lz).elim
      · obtain ⟨t,zt,tl⟩ := middle M (.inl rfl) (reverseRed M (lz.symm ▸ rd))
        have wt := ((R.cover t).resolve_left (fun u ↦ R.cut _ _ a u zt)).resolve_left
          (fun u ↦ R.cut _ _ u ll tl)
        have ty := early t wt tl
        exfalso
        exact (show ¬ Red (M.L t y) from by unfold Red; omega)
          (diagonal M (.inl rfl) tl ly yz zt)
      · exact a
    obtain ⟨h,lh,hi⟩ := extreme M rd (.inl rfl) l (insert z F)
    have zh := (hi z (by simp)).resolve_left (comparable M rd lz lh)
    have red : Red (M.L l h) := lh.symm ▸ rd
    obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) (reverseRed M red)
    have lw : R.L w := by
      rcases R.cover w with a | a | a
      · exact a
      · exact (R.cut _ _ a ll wl).elim
      · have sw : SparseAt M P.W w := by
          by_contra iw
          have := lo w (Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨a,iw⟩))
          have := flip M (.inl rfl) wl
          unfold Red at *
          omega
        have sz : SparseAt M P.W z := by
          by_contra iz
          have zy := (P.completeWall s low high).2 z y wz iz wy sy
          have := flip M (.inl rfl) yz
          unfold Red at zy
          omega
        have wz' := step M (.inl rfl) (early w a wl) yz (sparsePair a wz sw sz)
        have t := M.cyc w h z
        rw [wz',zh,flip M (.inl rfl) hw] at t
        contradiction
    have wh := ((R.cover h).resolve_left (fun a ↦ miss _ a lh)).resolve_left
      (fun a ↦ R.cut _ _ a lw hw)
    exact ⟨l,h,w,⟨red,hw,wl,fun _ e ↦ lo _ (by simp [e]),
      fun _ e ↦ hi _ (Finset.mem_insert_of_mem e)⟩,ll,wh,lw⟩
  choose l h w ret old upper mid using inward
  have thin := s.lower
  obtain ⟨Q,hit⟩ := frameOfReturns M l h w ret
  have ll : Set.Finite {x | P.forward.L x ∧ Q.forward.L x} := by
    apply thinMeet M thin
    intro F
    obtain ⟨D,s,e⟩ := hit F
    refine ⟨_,fun t ↦ ?_,old D,fun x fx a ↦ ((ret D).sides (s fx)).1 ((e _ fx).trans a)⟩
    have := (ret D).low _ (s t)
    rw [M.L_self] at this
    unfold Red at this
    omega
  have lw : Set.Finite {x | P.forward.L x ∧ Q.W x} := by
    apply thinMeet M thin
    intro F
    obtain ⟨D,s,e⟩ := hit F
    refine ⟨_,fun t ↦ ?_,mid D,fun x fx a ↦ by rw [e _ fx]; exact Q.fw _ a⟩
    have := (ret D).high _ (s t)
    rw [flip M (.inl rfl) (ret D).up] at this
    unfold Red at this
    omega
  have qy (y) (wy : P.W y) (sy : SparseAt M P.W y) : Q.forward.L y := by
    have ww : ¬ Q.W y := by
      intro qx
      obtain ⟨a,ra,miss⟩ := Q.wall _ qx
      let R (i : Bool) := if i then P.forward else Q.forward
      have both : Set.Finite {y | ∀ i, (R i).L y} :=
        ll.subset (fun _ t ↦ ⟨t true,t false⟩)
      apply wallUnion M R both y ra
      apply Set.Finite.subset sy
      rintro t ⟨xt,i,wt⟩
      cases i
      · exact (miss _ wt xt).elim
      · exact ⟨wt,xt.symm ▸ ra⟩
    rcases Q.forward.cover y with a | a | a
    · exact a
    · have fin := sy
      unfold SparseAt at fin
      obtain ⟨D,s,e⟩ := hit (insert y fin.toFinset)
      have fy : y ∈ insert y fin.toFinset := by simp
      have r := ((ret D).sides (s fy)).2 ((e _ fy).trans a)
      have := (ret D).high _ (s (Finset.mem_insert_of_mem
        (fin.mem_toFinset.mpr ⟨upper D,r⟩)))
      rw [M.L_self] at this
      unfold Red at this
      omega
    · exact (ww a).elim
  obtain ⟨u,lu,b,y,wy,sy,uy⟩ := below (ll.union lw).toFinset
  have out : u ∉ (ll.union lw).toFinset := by
    intro m
    have := b _ m
    rw [M.L_self] at this
    unfold Red at this
    omega
  rcases Q.forward.cover u with a | a | a
  · exact out ((ll.union lw).mem_toFinset.mpr (.inl ⟨lu,a⟩))
  · exact Q.forward.cut _ _ a (qy y wy sy) uy
  · exact out ((ll.union lw).mem_toFinset.mpr (.inr ⟨lu,a⟩))

end Frame

end RACatalog.S0N2.RA79
