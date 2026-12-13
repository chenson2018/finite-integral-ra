/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.UniversalPair

/-!
# Disjoint blue paths in a wall of 79₈₃

Suppose no two points of a rich set have infinitely many common red
neighbours there. If a new cut uses low points in the original lower
class, its wall can have at most one point of the old wall, provided
the new wall's internal signs remain available at the lower end.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} {M : code.Rep X}

/-- Within A, a set with arbitrarily fresh common red neighbours in A
contains at most one point. -/
theorem ThinPairs.oneMeet {A B : X → Prop} (few : ThinPairs M A) (r : RichIn M B A) :
    Set.Subsingleton {x | A x ∧ B x} := by
  classical
  intro x hx y hy
  by_contra ne
  have fin := few _ _ hx.1 hy.1 ne
  obtain ⟨z,out,a,s⟩ := r (insert x (insert y fin.toFinset))
  exact out (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (fin.mem_toFinset.mpr ⟨a,s x (by simp) hx.2,s y (by simp) hy.2⟩)))

namespace Frame

variable (P Q : Frame M)

theorem wallSignsOfSmall (small : Set.Finite {x | P.forward.L x ∧ Q.forward.L x})
    {x} (p : P.W x) (q : Q.W x) :
    ∃ d e, Red d ∧ Red e ∧ d ≠ e ∧
      Set.Infinite {y | P.W y ∧ ¬ Q.W y ∧ M.L x y = d} ∧
      Set.Infinite {y | Q.W y ∧ ¬ P.W y ∧ M.L x y = e} ∧
      (∀ y, P.W y → Red (M.L x y) → M.L x y = d) ∧
      (∀ y, Q.W y → Red (M.L x y) → M.L x y = e) := by
  let R (i : Bool) := if i then P.forward else Q.forward
  have s : Set.Finite {t | ∀ i, (R i).L t} :=
    small.subset (fun _ h ↦ ⟨h true,h false⟩)
  apply oppositeStars M P.wall Q.wall _ p q
  intro z d rd
  apply (wallUnion M R s z rd).mono
  rintro t ⟨zt,i,w⟩
  cases i
  · exact ⟨zt,.inr w⟩
  · exact ⟨zt,.inl w⟩

/-- At a shared wall point, the internal sign of Q is missing in P.
Low realizations of this sign must therefore enter the old lower class. -/
theorem sharedForcesLow (small : Set.Finite {x | P.forward.L x ∧ Q.forward.L x})
    (low : Q.LowAvailable) {x} (p : P.W x) (q : Q.W x) :
    Set.Infinite {y | P.forward.L y ∧ Q.W y} := by
  classical
  obtain ⟨d,e,_,re,ne,_,many,a,_⟩ := P.wallSignsOfSmall Q small p q
  obtain ⟨y,wy,_,xy⟩ := many.nonempty
  obtain ⟨F,t⟩ := P.forward.control (x := x) re fun z wz xz ↦
    ne ((a z wz (xz.symm ▸ re)).symm.trans xz)
  intro fin
  obtain ⟨l,c,xl,h⟩ := low x y q wy (xy.symm ▸ re) (F ∪ small.toFinset ∪ fin.toFinset)
  have pl := ((t l (xl.trans xy)).1 fun z m ↦ h z (by simp [m])).1
  have bad := h l (by
    rcases c with u | u
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (small.mem_toFinset.mpr ⟨pl,u⟩))
    exact Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨pl,u⟩))
  rw [M.L_self] at bad
  unfold Red at bad
  omega

variable {l h w : Finset X → X}
  (ret : ∀ F, Return M F (l F) (h F) (w F))
  (old : ∀ F, P.forward.L (l F))
  (hit : ∀ F : Finset X, ∃ D : Finset X, F ⊆ D ∧ ∀ x ∈ F, M.L x (w D) = Q.f x)

include old ret hit in
theorem oneLower (few : ThinPairs M P.forward.L) :
    Set.Subsingleton {x | P.forward.L x ∧ Q.forward.L x} := by
  apply few.oneMeet
  intro F
  obtain ⟨D,s,t⟩ := hit F
  refine ⟨l D,fun a ↦ ?_,old D,fun x m b ↦ ((ret D).sides (s m)).1 ((t _ m).trans b)⟩
  have := (ret D).low _ (s a)
  rw [M.L_self] at this
  unfold Red at this
  omega

include old ret hit in
/-- Two shared wall points force the new middle into the old lower class.
A single shared wall point forces infinitely many new wall points there,
so this contradicts thinness of the old lower class. -/
theorem oneWall (few : ThinPairs M P.forward.L) (thin : ThinPairs M P.W)
    (low : Q.LowAvailable) : Set.Subsingleton {x | P.W x ∧ Q.W x} := by
  classical
  intro x hx y hy
  by_contra ne
  have small := (P.oneLower Q ret old hit few).finite
  have many := P.sharedForcesLow Q small low hx.1 hx.2
  apply many
  apply Set.Subsingleton.finite
  apply few.oneMeet
  intro F
  have fin := thin x y hx.1 hy.1 ne
  obtain ⟨D,s,t⟩ := hit (insert x (insert y (fin.toFinset ∪ F)))
  have out : w D ∉ insert x (insert y (fin.toFinset ∪ F)) := by
    intro m
    have a := (ret D).high _ (s m)
    rw [flip M (.inl rfl) (ret D).up] at a
    unfold Red at a
    omega
  have wl : P.forward.L (w D) := by
    rcases P.forward.cover (w D) with a | a | a
    · exact a
    · exact (P.forward.cut _ _ a (old D) (ret D).down).elim
    exact (out (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (fin.mem_toFinset.mpr ⟨a,by rw [t x (by simp)]; exact Q.fw _ hx.2,
        by rw [t y (by simp)]; exact Q.fw _ hy.2⟩))))).elim
  exact ⟨w D,fun m ↦ out (by simp [m]),wl,fun z m b ↦ by
    rw [t z (by simp [m])]
    exact Q.fw _ b⟩

/-- A low point of L can be chosen with the given red sign at p. -/
def LowSignAt (p : X) (d : ℕ) :=
  ∀ F : Finset X, ∃ l, P.forward.L l ∧ M.L p l = d ∧
    ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4

theorem noSharedLowSign (small : Set.Finite {x | P.forward.L x ∧ Q.forward.L x})
    {p y} (wp : P.W p) (qp : Q.W p) (wy : P.W y) (py : Red (M.L p y)) :
    ¬ P.LowSignAt p (M.L p y) := by
  classical
  obtain ⟨d,e,_,_,ne,_,_,a,b⟩ := P.wallSignsOfSmall Q small wp qp
  obtain ⟨F,c⟩ := Q.forward.control py fun z wz pz ↦
    ne ((a y wy py).symm.trans (pz.symm.trans (b z wz (pz.symm ▸ py))))
  intro get
  obtain ⟨l,ll,pl,lo⟩ := get (F ∪ small.toFinset)
  have ql := ((c l pl).1 fun t m ↦ lo t (Finset.mem_union_left _ m)).1
  have bad := lo l (Finset.mem_union_right _ (small.mem_toFinset.mpr ⟨ll,ql⟩))
  rw [M.L_self] at bad
  unfold Red at bad
  omega

theorem lowLeavesOfShared (small : Set.Finite {x | P.forward.L x ∧ Q.forward.L x})
    (low : P.LowAvailable) {p} (wp : P.W p) (qp : Q.W p) : P.LowLeaves p := by
  classical
  obtain ⟨d,_,rd,_,_,inf,_⟩ := P.wallSignsOfSmall Q small wp qp
  obtain ⟨y,wy,_,py⟩ := inf.nonempty
  have r : Red (M.L p y) := py.symm ▸ rd
  have no := P.noSharedLowSign Q small wp qp wy r
  unfold LowSignAt at no
  push Not at no
  obtain ⟨E,stop⟩ := no
  refine ⟨wp,fun F ↦ ?_⟩
  obtain ⟨l,c,pl,lo⟩ := low p y wp wy r (F ∪ E)
  have w' : P.W l := c.resolve_left fun ll ↦ by
    obtain ⟨t,ht,n,m⟩ := stop l ll pl
    exact m ((lo _ (Finset.mem_union_right _ ht)).resolve_left n)
  exact ⟨l,w',pl.symm ▸ r,fun t m ↦ lo t (Finset.mem_union_left _ m)⟩

variable (few : ThinPairs M P.forward.L) (thin : ThinPairs M P.W)
    (avail : ∀ R : Frame M, R.LowAvailable)

include few in
private theorem pathWall (low : P.LowAvailable) {p y} (wp : P.W p) (wy : P.W y)
    (py : Red (M.L p y)) (get : P.LowSignAt p (M.L p y)) :
    ∃ E : Set X, (ThinPairs M P.W → (∀ R : Frame M, R.LowAvailable) → E.Subsingleton) ∧
      (∀ x ∈ E, P.LowLeaves x) ∧
      ∀ u t, P.W u → P.W t → Red (M.L p u) → M.L u t = 3 → M.L t p = 3 → u ∈ E ∨ t ∈ E := by
  classical
  have : Nonempty X := ⟨p⟩
  have g := get
  choose l old lab bot using g
  have r (F) : Red (M.L (l F) p) := reverseRed M ((lab F).symm ▸ py)
  choose h lh top using fun F ↦ extreme M (r F) (.inl rfl) (l F) F
  have edge (F) : Red (M.L (l F) (h F)) := (lh F).symm ▸ r F
  choose w up down using fun F ↦ middle M (.inl rfl) (reverseRed M (edge F))
  have ret (F) : Return M F (l F) (h F) (w F) := ⟨edge F,up F,down F,bot F,top F⟩
  obtain ⟨R,hit⟩ := frameOfReturns M l h w ret
  have small := (P.oneLower R ret old hit few).finite
  have lp : R.forward.L p := by
    apply (R.forward.cover p).resolve_right
    rintro (a | a)
    · obtain ⟨D,s,e⟩ := hit {p}
      have m := Finset.mem_singleton_self p
      exact comparable M (r D) rfl (lh D) (((ret D).sides (s m)).2 ((e _ m).trans a))
    exact P.noSharedLowSign R small wp a wy py get
  refine ⟨_,fun thin avail ↦ P.oneWall R ret old hit few thin (avail R),
    fun x m ↦ P.lowLeavesOfShared R small low m.1 m.2,?_⟩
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
  · exact .inr ⟨wt,((R.forward.cover t).resolve_left
      fun b ↦ R.forward.cut _ _ a b ut).resolve_left fun b ↦ R.forward.cut _ _ b lp tp⟩
  exact .inl ⟨wu,a⟩

include few thin avail in
/-- All two-step blue paths in the wall from a red neighbour of p to p
meet the same exceptional set, of size at most one. -/
theorem pathCut {p y} (wp : P.W p) (wy : P.W y) (py : Red (M.L p y))
    (get : P.LowSignAt p (M.L p y)) :
    ∃ E : Set X, E.Subsingleton ∧ (∀ x ∈ E, P.LowLeaves x) ∧
    ∀ u t, P.W u → P.W t → Red (M.L p u) → M.L u t = 3 → M.L t p = 3 → u ∈ E ∨ t ∈ E := by
  obtain ⟨E,a,b,c⟩ := P.pathWall few (avail P) wp wy py get
  exact ⟨E,a thin avail,b,c⟩

theorem signOfBound (low : P.LowAvailable) {p y} (wp : P.W p) (wy : P.W y)
    (py : Red (M.L p y)) (np : ¬ P.LowLeaves p) : P.LowSignAt p (M.L p y) := by
  classical
  have bad : ¬ ∀ F : Finset X, ∃ l, P.W l ∧ Red (M.L p l) ∧
      ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4 := fun a ↦ np ⟨wp,a⟩
  push Not at bad
  obtain ⟨F,stop⟩ := bad
  intro G
  obtain ⟨l,c,e,t⟩ := low p y wp wy py (F ∪ G)
  refine ⟨l,c.resolve_right ?_,e,fun _ m ↦ t _ (Finset.mem_union_right _ m)⟩
  intro w'
  obtain ⟨x,m,n,h⟩ := stop l w' (e.symm ▸ py)
  exact h ((t x (Finset.mem_union_left _ m)).resolve_left n)

include few in
theorem lowOfShortcut (low : P.LowAvailable) {x y z} (wx : P.W x) (wy : P.W y) (wz : P.W z)
    (xy : M.L x y = 3) (yz : M.L y z = 3) (xz : Red (M.L x z)) :
    P.LowLeaves x ∨ P.LowLeaves y ∨ P.LowLeaves z := by
  by_cases h : P.LowLeaves z
  · exact .inr (.inr h)
  have zx := reverseRed M xz
  obtain ⟨_,_,e,t⟩ := P.pathWall few low wz wx zx
    (P.signOfBound low wz wx zx h)
  exact (t x y wx wy zx xy yz).elim (fun m ↦ .inl (e x m)) (fun m ↦ .inr (.inl (e y m)))

/-- An initial segment of one signed neighbourhood is low over F. -/
private theorem lowTail {p : X} {d : ℕ} (rd : Red d) (F : Finset X) :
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

include few in
/-- Sufficiently low points of the lower class lie below all wall
neighbours of y whenever the latter are bounded below. Two distinct
lower contacts suffice to protect the comparison. -/
theorem earlyBound {y p} (wy : P.W y) (wp : P.W p) (yp : Red (M.L y p))
    (ny : ¬ P.LowLeaves y) (get : P.LowSignAt y (M.L y p)) :
    ∃ E : Finset X, ∀ l, P.forward.L l → (∀ t ∈ E, Red (M.L t l) ∨ M.L t l = 4) →
      ∀ t, P.W t → M.L t l = 3 → ¬ Red (M.L t y) := by
  classical
  have bad : ¬ ∀ F : Finset X, ∃ t, P.W t ∧ Red (M.L y t) ∧
      ∀ u ∈ F, Red (M.L u t) ∨ M.L u t = 4 := fun e ↦ ny ⟨wy,e⟩
  push Not at bad
  obtain ⟨F,stop⟩ := bad
  obtain ⟨b,yb,k⟩ := lowTail (p := y) yp F
  obtain ⟨a,la,ya,ha⟩ := get {b}
  obtain ⟨c,lc,yc,hc⟩ := get {a,b}
  have ac : a ≠ c := by
    intro e
    have := hc a (by simp)
    rw [e,M.L_self] at this
    unfold Red at this
    omega
  have fin := few a c la lc ac
  refine ⟨insert a (insert c fin.toFinset),fun l ll lo t wt tl ty ↦ ?_⟩
  have yt := reverseRed M ty
  have eq : M.L y t = M.L y p := by
    obtain ⟨d,rd,no⟩ := P.wall y wy
    have := no t wt
    have := no p wp
    unfold Red at *
    omega
  have enough {v} (yv : M.L y v = M.L y p) (vb : Red (M.L b v) ∨ M.L b v = 4)
      (vl : M.L v l = 4) : False := by
    have tv := step M (.inl rfl) tl (flip M (.inr rfl) vl) (comparable M yp eq yv)
    have bt := vb.resolve_left (comparable M yp yb yv)
    have tb := step M (.inl rfl) tv (flip M (.inr rfl) bt) (comparable M yp eq yb)
    obtain ⟨u,m,n,e⟩ := stop t wt yt
    exact e ((k t eq tb u m).resolve_left n)
  have al := (lo a (by simp)).resolve_right (enough ya (ha b (by simp)))
  have cl := (lo c (by simp)).resolve_right (enough yc (hc b (by simp)))
  have z := lo l (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (fin.mem_toFinset.mpr ⟨ll,al,cl⟩)))
  rw [M.L_self] at z
  unfold Red at z
  omega

include few thin in
/-- Under the two local thinness hypotheses, either some internal wall
sign eventually requires H for low contacts, or there is a fixed wall
point with arbitrarily low red neighbours in the wall. -/
theorem existsLowLeaves [Nonempty X] (low : P.LowAvailable) :
    ∃ p, P.LowLeaves p := by
  classical
  by_contra! no
  obtain ⟨p,y,wp,wy,py⟩ :=
    separator M P.forward.cover P.forward.low P.forward.high P.forward.cut
  have yp := reverseRed M py
  have gp := P.signOfBound low wp wy py (no p)
  have gy := P.signOfBound low wy wp yp (no y)
  obtain ⟨E,early⟩ := P.earlyBound few wy wp yp (no y) gy
  have trans (w z) (a : P.W w) (_ : w ∉ (∅ : Finset X)) (b : P.W z)
      (c : M.L w y = 3) (d : M.L y z = 3) : M.L w z = 3 := by
    apply step M (.inl rfl) c d
    intro wz
    exact (P.lowOfShortcut few low a wy b c d wz).elim (no w)
      (fun t ↦ t.elim (no y) (no z))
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
  have ll := (P.oneLower R ret old lim few).finite
  have lw : Set.Finite {x | P.forward.L x ∧ R.W x} := by
    apply Set.Subsingleton.finite
    apply few.oneMeet
    intro F
    obtain ⟨D,s,e⟩ := lim F
    refine ⟨w D,fun m ↦ ?_,mid D,fun x f b ↦ by rw [e _ f]; exact R.fw _ b⟩
    have := (ret D).high _ (s m)
    rw [flip M (.inl rfl) (ret D).up] at this
    unfold Red at this
    omega
  have wh : Set.Subsingleton {x | P.W x ∧ R.forward.H x} := by
    apply thin.oneMeet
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
  have e : p = y := wh ⟨wp,above wp yp gy⟩ ⟨wy,above wy py gp⟩
  rw [e,M.L_self] at py
  exact (by unfold Red; decide : ¬ Red 0) py

end Frame

end RACatalog.S0N2.RA79
