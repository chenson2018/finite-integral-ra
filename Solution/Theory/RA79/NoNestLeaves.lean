/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.NoTail

/-!
# Moving almost the entire wall below a new cut without nesting

For a fixed point y on a wall, an unbounded family of lower contacts
of the same sign protects blue comparisons with low points. A failure
of this bound supplies common neighbours for every finite sample of
the family, giving nesting. The same alternative controls the overlap
of two walls obtained from successive returns.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P Q : Frame M) (n : ¬ Nested M)

section

variable {l h w : Finset X → X}
  (ret : ∀ F, Return M F (l F) (h F) (w F))
  (old : ∀ F, P.forward.L (l F))
  (hit : ∀ F : Finset X, ∃ D : Finset X, F ⊆ D ∧ ∀ x ∈ F, M.L x (w D) = Q.f x)

include n old ret hit in
theorem finiteLower : Set.Finite {x | P.forward.L x ∧ Q.forward.L x} := by
  apply overlap M n (P.colourRich (.inl rfl))
  intro F
  obtain ⟨D,s,t⟩ := hit F
  refine ⟨l D,fun a ↦ ?_,old D,fun x m b ↦ ((ret D).sides (s m)).1 ((t _ m).trans b)⟩
  have := (ret D).low _ (s a)
  rw [M.L_self] at this
  unfold Red at this
  omega

include n old ret hit in
/-- Every middle point belongs to the old lower class or the old wall.
Infinitely many points in the overlap would force both choices to fail. -/
theorem finiteWall : Set.Finite {x | P.W x ∧ Q.W x} := by
  classical
  by_contra ww
  obtain ⟨x,px,qx⟩ := Set.Infinite.nonempty ww
  have ll := P.finiteLower Q n ret old hit
  have lw := P.sharedForcesLow Q ll (Q.lowAvailableOfNoNested n) px qx
  apply lw
  apply overlap M n (P.colourRich (.inl rfl))
  intro F
  by_contra! bad
  apply ww
  apply overlap M n P.richW
  intro E
  obtain ⟨D,s,t⟩ := hit (F ∪ E)
  have out : w D ∉ F ∪ E := by
    intro m
    have := (ret D).high _ (s m)
    rw [flip M (.inl rfl) (ret D).up] at this
    unfold Red at this
    omega
  have red (z) (m : z ∈ F ∪ E) (q : Q.W z) : Red (M.L z (w D)) := by
    rw [t _ m]
    exact Q.fw _ q
  have nl : ¬ P.forward.L (w D) := by
    intro a
    obtain ⟨z,m,q,u⟩ := bad (w D) (fun e ↦ out (by simp [e])) a
    exact u (red z (by simp [m]) q)
  have wall := ((P.forward.cover (w D)).resolve_left nl).resolve_left
    (fun u ↦ P.forward.cut _ _ u (old D) (ret D).down)
  exact ⟨w D,fun e ↦ out (by simp [e]),wall,fun z m ↦ red z (by simp [m])⟩

end

include n in
private theorem blockedPath (low : P.LowAvailable) {p y} (wp : P.W p) (wy : P.W y)
    (py : Red (M.L p y)) (get : P.LowSignAt p (M.L p y)) :
    ∀ u t, P.W u → P.W t → Red (M.L p u) → M.L u t = 3 → M.L t p = 3 →
      P.LowLeaves u ∨ P.LowLeaves t := by
  classical
  have : Nonempty X := ⟨p⟩
  have supply := get
  choose l old lab bot using supply
  have r (F) : Red (M.L (l F) p) := reverseRed M ((lab F).symm ▸ py)
  choose h lh top using fun F ↦ extreme M (r F) (.inl rfl) (l F) F
  have edge (F) : Red (M.L (l F) (h F)) := (lh F).symm ▸ r F
  choose w up down using fun F ↦ middle M (.inl rfl) (reverseRed M (edge F))
  have ret (F) : Return M F (l F) (h F) (w F) := ⟨edge F,up F,down F,bot F,top F⟩
  obtain ⟨R,hit⟩ := frameOfReturns M l h w ret
  have small := P.finiteLower R n ret old hit
  have lp : R.forward.L p := by
    apply (R.forward.cover p).resolve_right
    rintro (a | a)
    · obtain ⟨D,s,e⟩ := hit {p}
      have m := Finset.mem_singleton_self p
      exact comparable M (r D) rfl (lh D) (((ret D).sides (s m)).2 ((e _ m).trans a))
    exact P.noSharedLowSign R small wp a wy py get
  intro u t wu wt pu ut tp
  have notLow : ¬ R.forward.L u := by
    intro a
    obtain ⟨d,rd,miss⟩ := P.wall p wp
    have eq : M.L p u = M.L p y := by
      have := miss u wu
      have := miss y wy
      unfold Red at *
      omega
    obtain ⟨D,s,e⟩ := hit {u}
    have m := Finset.mem_singleton_self u
    exact comparable M py eq (lab D) (((ret D).sides (s m)).1 ((e _ m).trans a))
  rcases (R.forward.cover u).resolve_left notLow with a | a
  · exact .inr (P.lowLeavesOfShared R small low wt (((R.forward.cover t).resolve_left
      fun b ↦ R.forward.cut _ _ a b ut).resolve_left fun b ↦ R.forward.cut _ _ b lp tp))
  exact .inl (P.lowLeavesOfShared R small low wu a)

/-- An initial segment of one signed neighbourhood is low over F. -/
private theorem initialBound {p : X} {d : ℕ} (rd : Red d) (F : Finset X) :
    ∃ b, M.L p b = d ∧ ∀ x, M.L p x = d → M.L x b = 3 →
      ∀ t ∈ F, Red (M.L t x) ∨ M.L t x = 4 := by
  obtain ⟨b,pb,k⟩ := highTail (BlueDual.dual M) p rd F
  have eq (x) : (BlueDual.dual M).L p x = d ↔ M.L p x = d := by
    change BlueDual.swap _ = d ↔ _
    exact ⟨fun e ↦ (BlueDual.invol _).symm.trans ((congrArg BlueDual.swap e).trans
      (BlueDual.fixed rd)),fun e ↦ (congrArg BlueDual.swap e).trans (BlueDual.fixed rd)⟩
  refine ⟨b,(eq b).mp pb,fun x px xb t m ↦ ?_⟩
  have bx := flip M (.inl rfl) xb
  have e := k x ((eq x).mpr px) (by change BlueDual.swap _ = _; rw [bx]; rfl) t m
  rcases e with r | u
  · exact .inl ((BlueDual.red _).mp r)
  change BlueDual.swap (M.L t x) = 3 at u
  exact .inr ((BlueDual.invol _).symm.trans (congrArg BlueDual.swap u))

include n in
private theorem protectLower {y p} (wy : P.W y) (wp : P.W p) (yp : Red (M.L y p))
    (ny : ¬ P.LowLeaves y) (get : P.LowSignAt y (M.L y p)) :
    ∃ E : Finset X, ∀ l, P.forward.L l → (∀ t ∈ E, Red (M.L t l) ∨ M.L t l = 4) →
      ∀ t, P.W t → M.L t l = 3 → ¬ Red (M.L t y) := by
  classical
  have bad : ¬ ∀ F : Finset X, ∃ t, P.W t ∧ Red (M.L y t) ∧
      ∀ u ∈ F, Red (M.L u t) ∨ M.L u t = 4 := fun e ↦ ny ⟨wy,e⟩
  push Not at bad
  obtain ⟨F,stop⟩ := bad
  obtain ⟨b,yb,k⟩ := initialBound (p := y) yp F
  let A (x) := P.forward.L x ∧ M.L y x = M.L y p ∧ M.L b x = 4
  have inf : Set.Infinite {x | A x} := by
    intro fin
    obtain ⟨x,l,d,h⟩ := get (insert b fin.toFinset)
    have bx := (h b (by simp)).resolve_left (comparable M yp yb d)
    have z := h x (Finset.mem_insert_of_mem (fin.mem_toFinset.mpr ⟨l,d,bx⟩))
    rw [M.L_self] at z
    unfold Red at z
    omega
  by_contra! fail
  apply n
  refine ⟨_,A,P.colourRich (.inl rfl),fun _ t ↦ t.1,inf,?_⟩
  intro E
  obtain ⟨l,ll,lo,t,wt,tl,ty⟩ := fail E
  refine ⟨l,?_,ll,?_⟩
  · intro m
    have := lo l m
    rw [M.L_self] at this
    unfold Red at this
    omega
  rintro v m ⟨_,yv,vb⟩
  have yt := reverseRed M ty
  have eq : M.L y t = M.L y p := by
    obtain ⟨d,rd,no⟩ := P.wall y wy
    have := no t wt
    have := no p wp
    unfold Red at *
    omega
  refine (lo v m).resolve_right fun vl ↦ ?_
  have tv := step M (.inl rfl) tl (flip M (.inr rfl) vl) (comparable M yp eq yv)
  have tb := step M (.inl rfl) tv (flip M (.inr rfl) vb) (comparable M yp eq yb)
  obtain ⟨u,a,d,e⟩ := stop t wt yt
  exact e ((k t eq tb u a).resolve_left d)

include n in
/-- A fixed wall point has arbitrarily low red neighbours in the wall. -/
theorem lowLeavesOfNoNested [Nonempty X] : ∃ p, P.LowLeaves p := by
  have low := P.lowAvailableOfNoNested n
  classical
  by_contra! no
  obtain ⟨p,y,wp,wy,py⟩ :=
    separator M P.forward.cover P.forward.low P.forward.high P.forward.cut
  have yp := reverseRed M py
  have gp := P.signOfBound low wp wy py (no p)
  have gy := P.signOfBound low wy wp yp (no y)
  obtain ⟨E,early⟩ := P.protectLower n wy wp yp (no y) gy
  have trans (w z) (a : P.W w) (_ : w ∉ (∅ : Finset X)) (b : P.W z)
      (c : M.L w y = 3) (d : M.L y z = 3) : M.L w z = 3 := by
    apply step M (.inl rfl) c d
    intro wz
    have zw := reverseRed M wz
    exact (P.blockedPath n low b a zw (P.signOfBound low b a zw (no z))
      w y a wy zw c d).elim (no w) (no y)
  have chooseReturn (F : Finset X) :
      ∃ l h w, Return M F l h w ∧ P.forward.L l ∧ P.W h ∧ P.forward.L w := by
    obtain ⟨l,ll,pl,lo⟩ := gp (insert y (E ∪ F))
    have ly := flip M (.inr rfl) ((lo y (by simp)).resolve_left (comparable M py rfl pl))
    obtain ⟨h,w,r,wh,lw⟩ := P.inwardFrom ∅ trans F ll ly
      (fun t m ↦ lo _ (by rw [Finset.union_empty] at m; simp [m]))
      (fun t a u ↦ step M (.inl rfl) u ly (early l ll (fun z e ↦ lo _ (by simp [e])) t a u))
    exact ⟨l,h,w,r,ll,wh,lw⟩
  choose l h w ret old upper mid using chooseReturn
  obtain ⟨R,lim⟩ := frameOfReturns M l h w ret
  have ll := P.finiteLower R n ret old lim
  have lw : Set.Finite {x | P.forward.L x ∧ R.W x} := by
    apply overlap M n (P.colourRich (.inl rfl))
    intro F
    obtain ⟨D,s,e⟩ := lim F
    refine ⟨w D,fun m ↦ ?_,mid D,fun x f b ↦ by rw [e _ f]; exact R.fw _ b⟩
    have := (ret D).high _ (s m)
    rw [flip M (.inl rfl) (ret D).up] at this
    unfold Red at this
    omega
  have wh : Set.Finite {x | P.W x ∧ R.forward.H x} := by
    apply overlap M n P.richW
    intro F
    obtain ⟨D,s,e⟩ := lim F
    refine ⟨h D,fun m ↦ ?_,upper D,fun x f b ↦ ((ret D).sides (s f)).2 ((e _ f).trans b)⟩
    have := (ret D).high _ (s m)
    rw [M.L_self] at this
    unfold Red at this
    omega
  have above {x z} (a : P.W x) (r : Red (M.L z x)) (g : P.LowSignAt z (M.L z x)) :
      R.forward.H x := by
    refine ((R.forward.cover x).resolve_left ?_).resolve_right ?_
    · intro m
      obtain ⟨u,lu,zu,s⟩ := g (insert x (ll.union lw).toFinset)
      have xu := (s x (by simp)).resolve_left (comparable M r rfl zu)
      have out : u ∉ (ll.union lw).toFinset := by
        intro e
        have := s u (Finset.mem_insert_of_mem e)
        rw [M.L_self] at this
        unfold Red at this
        omega
      rcases R.forward.cover u with t | t | t
      · exact out ((ll.union lw).mem_toFinset.mpr (.inl ⟨lu,t⟩))
      · exact R.forward.cut _ _ t m (flip M (.inr rfl) xu)
      exact out ((ll.union lw).mem_toFinset.mpr (.inr ⟨lu,t⟩))
    exact fun b ↦ no x (P.lowLeavesOfShared R ll low a b)
  apply recurrentEnds M P.blue P.cover P.cut P.low P.high P.f P.fl P.fw P.frequent
  apply wh.subset
  rintro x ⟨wx,z,wz,xz⟩
  have zx := reverseRed M xz
  exact ⟨wx,above wx zx (P.signOfBound low wz wx zx (no z))⟩

include n in
theorem highLeavesOfNoNested [Nonempty X] : ∃ p, P.HighLeaves p := by
  obtain ⟨p,h⟩ := (BlueDual.reflect P).lowLeavesOfNoNested (mt (BlueDual.nested M).mp n)
  exact ⟨p,(P.dualLow _).mp h⟩

/-- Almost the whole old wall is below the new cut. The common lower
side, the part of the wall on the new upper side and the shared wall
are all finite. -/
structure BelowAlmost (Q : Frame M) : Prop where
  ll : Set.Finite {x | P.forward.L x ∧ Q.forward.L x}
  wh : Set.Finite {x | P.W x ∧ Q.forward.H x}
  ww : Set.Finite {x | P.W x ∧ Q.W x}
  contacts : Q.LowContacts
  supply : ∀ F : Finset X, ∃ l, P.forward.L l ∧
    (∀ x ∈ F, Q.forward.L x → Red (M.L x l)) ∧
    ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4

include n in
theorem belowWallOfNoNested [Nonempty X] : ∃ Q : Frame M, P.BelowAlmost Q := by
  classical
  obtain ⟨p,_,get⟩ := P.highLeavesOfNoNested n
  have pick (F : Finset X) : ∃ l h w, Return M F l h w ∧ P.forward.L l ∧ P.W h := by
    obtain ⟨h,wh,_,hi⟩ := get F
    obtain ⟨d,rd,no⟩ := P.wall h wh
    obtain ⟨E,rule⟩ := P.forward.control rd no
    obtain ⟨l,hl,lo⟩ := extreme M rd (.inr rfl) h (E ∪ F)
    have ll := ((rule l hl).1 (fun _ m ↦ lo _ (Finset.mem_union_left _ m))).1
    have r : Red (M.L h l) := hl.symm ▸ rd
    obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) r
    exact ⟨l,h,w,⟨reverseRed M r,hw,wl,fun _ m ↦ lo _ (Finset.mem_union_right _ m),hi⟩,ll,wh⟩
  choose l h w ret old wh using pick
  obtain ⟨Q,hit⟩ := frameOfReturns M l h w ret
  refine ⟨Q,P.finiteLower Q n ret old hit,?_,P.finiteWall Q n ret old hit,
    Q.lowContactsOfReturns ret hit,?_⟩
  · apply overlap M n P.richW
    intro F
    obtain ⟨D,s,e⟩ := hit F
    refine ⟨h D,fun m ↦ ?_,wh D,fun x m b ↦ ((ret D).sides (s m)).2 ((e _ m).trans b)⟩
    have := (ret D).high _ (s m)
    rw [M.L_self] at this
    unfold Red at this
    omega
  intro F
  obtain ⟨D,s,e⟩ := hit F
  exact ⟨l D,old D,fun x m b ↦ ((ret D).sides (s m)).1 ((e _ m).trans b),
    fun x m ↦ (ret D).low _ (s m)⟩

namespace BelowAlmost

variable {P Q} (r : P.BelowAlmost Q)

include r in
theorem exceptions : ∃ E : Finset X, ∀ x, P.W x → x ∉ E → Q.forward.L x := by
  classical
  refine ⟨(r.wh.union r.ww).toFinset,fun x w out ↦ ?_⟩
  apply (Q.forward.cover x).resolve_right
  intro d
  exact out ((r.wh.union r.ww).mem_toFinset.mpr
    (d.imp (fun h ↦ ⟨w,h⟩) (fun u ↦ ⟨w,u⟩)))

include r in
/-- Without a half-graph the new frame is necessarily forward. -/
theorem orientation (none : ∀ x y a b, ¬ HalfGraph M x y a b)
    {p} (g : P.HighLeaves p) : Q.b = 3 := by
  classical
  rcases Q.blue with a|a
  · exact a
  obtain ⟨E,e⟩ := r.exceptions
  obtain ⟨F,t⟩ := Q.excludeHighTest none
  obtain ⟨h,w,_,s⟩ := g.2 (E ∪ F)
  have out : h ∉ E := by
    intro m
    have := s h (Finset.mem_union_left _ m)
    rw [M.L_self] at this
    unfold Red at this
    omega
  have u : Q.f h = 3 := e h w out
  have v := t h (fun _ m ↦ by rw [a]; exact s _ (Finset.mem_union_right _ m))
  rcases (Q.cover h).resolve_right (fun q ↦ q.elim v (fun z ↦ by
      have := Q.fw h z
      unfold Red at this
      omega)) with l
  have := Q.fl h l
  omega

end BelowAlmost

include n in
theorem aboveWallOfNoNested [Nonempty X] :
    ∃ S : Frame M, P.Far S ∧ ∃ E : Finset X, ∀ x, P.W x → x ∉ E → S.forward.H x := by
  obtain ⟨T,t⟩ := (BlueDual.reflect P).belowWallOfNoNested (mt (BlueDual.nested M).mp n)
  obtain ⟨E,e⟩ := t.exceptions
  have aux : ∃ S : Frame (BlueDual.dual (BlueDual.dual M)),
      Set.Finite {x | P.W x ∧ S.W x} ∧ ∀ x, P.W x → x ∉ E → S.forward.H x := by
    refine ⟨BlueDual.reflect T,t.ww,fun x w n ↦ ?_⟩
    change BlueDual.swap (T.f x) = 4
    rw [show T.f x = 3 from e x w n]
    rfl
  rw [BlueDual.twice] at aux
  obtain ⟨S,f,a⟩ := aux
  exact ⟨S,f,E,a⟩

end RACatalog.S0N2.RA79.Frame
