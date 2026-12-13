/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Available
public import Solution.Theory.RA79.CrossingLimits
public import Solution.Theory.RA79.LimitCut

/-!
# One-sided independent limits force red half-graphs

Use realizations of a one-sided limit as the high points of returns.
Each resulting frame has the same upper class. Without a half-graph
the low and middle points cannot both avoid this class.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.PageCover

variable {X : Type*} {M : code.Rep X} {W : X → Prop}

private def Matches (M : code.Rep X) (W : X → Prop) (x h : X) :=
  (W x ↔ Red (M.L x h)) ∧ (Red (M.L x h) ∨ M.L x h = 3)

/-- The upper class is maximal independent whenever independent.
Every point in either other block has a missing sign reaching it. -/
private theorem upperEq (P : Partition M) (ind : Independent M W)
    (sub : ∀ x, P.H x → W x) : ∀ x, P.H x ↔ W x := by
  intro x
  refine ⟨sub x,fun wx ↦ ?_⟩
  rcases P.cover x with l|h|w
  · obtain ⟨d,r,miss⟩ := P.low _ l
    obtain ⟨y,hy,_,_,xy⟩ := (exclusiveContacts M P.cover (P.noHigh x) (P.noWall x) r miss).1
    exact (ind x y wx (sub y hy) (xy.symm ▸ r)).elim
  · exact h
  obtain ⟨d,r,miss⟩ := P.wall _ w
  have cov (t) : P.W t ∨ P.H t ∨ P.L t := by have := P.cover t; tauto
  obtain ⟨y,hy,_,_,xy⟩ := (exclusiveContacts M cov (P.noHigh x) (P.noLow x) r miss).1
  exact (ind x y wx (sub y hy) (xy.symm ▸ r)).elim

private theorem extract [Nonempty X] (ind : Independent M W) (T : X → Prop)
    (supply : ∀ F : Finset X, ∃ l h m, Return M F l h m ∧ T l ∧ ∀ x ∈ F, Matches M W x h) :
    ∃ P : Frame M, (∀ x, P.forward.H x ↔ W x) ∧
      ∀ F : Finset X, ∃ l h m, Return M F l h m ∧ T l ∧
        ∀ x ∈ F, Matches M W x h ∧ M.L x m = P.f x := by
  classical
  choose l h m ret t matchH using supply
  obtain ⟨P,hit⟩ := frameOfReturns M l h m ret
  refine ⟨P,upperEq P.forward ind ?_,fun F ↦ ?_⟩
  · intro x hx
    obtain ⟨D,sub,e⟩ := hit {x}
    have xm : M.L x (m D) = 4 := (e x (by simp)).trans hx
    have a := matchH D x (sub (by simp))
    apply a.1.mpr
    refine a.2.resolve_right fun xh ↦ ?_
    have u := M.cyc x (m D) (h D)
    rw [xh,(ret D).up,xm] at u
    contradiction
  obtain ⟨D,sub,e⟩ := hit F
  have r := ret D
  exact ⟨_,_,_,⟨r.edge,r.up,r.down,fun x i ↦ r.low x (sub i),fun x i ↦ r.high x (sub i)⟩,
    t D,fun x i ↦ ⟨matchH D x (sub i),e x i⟩⟩

/-- When low points avoid W, high points see later middles in red. -/
private theorem cross (free : ∀ x y a b, ¬ HalfGraph M x y a b)
    (T : X → X → X → Prop) (R : X → X → X → X → Prop)
    (supply : ∀ F : Finset X, ∃ l h m, Return M F l h m ∧ (¬ W l ∧ T l h m) ∧
      ∀ x ∈ F, Matches M W x h ∧ R x l h m) (E : Finset X) :
    ∃ l h m l' h' m', T l h m ∧ (∀ x ∈ E, Matches M W x h) ∧
      Red (M.L h m') ∧ R h l' h' m' ∧ W m := by
  obtain ⟨p,d,row,rel,_,eq,sym,two⟩ := returnPatterns M free
    (fun l h m ↦ ¬ W l ∧ T l h m) (fun x l h m ↦ Matches M W x h ∧ R x l h m) supply E
  have n : ¬ Red (d 0 1).val := by
    rw [← eq 0 1 0 1 (by decide)]
    exact mt (rel 0 1 (by decide) 0).1.1.mpr (row 0).2.1.1
  have r := (two.resolve_right (fun e ↦ n (e.elim And.left And.left))).2.1
  refine ⟨_,_,_,_,_,_,(row 0).2.1.2,fun x i ↦ ((row 0).2.2 x i).1,
    ?_,(rel 0 1 (by decide) 1).2,(rel 0 1 (by decide) 2).1.1.mpr ?_⟩
  · rwa [eq 1 2 0 1 (by decide)]
  rw [eq 2 1 0 1 (by decide)]
  exact (sym 1 2).mp r

private theorem impossible [Nonempty X] (ind : Independent M W)
    (free : ∀ x y a b, ¬ HalfGraph M x y a b)
    (sample : ∀ F : Finset X, ∃ h, ∀ x ∈ F, Matches M W x h) : False := by
  classical
  obtain ⟨P,upper,_⟩ := extract ind (fun _ ↦ True) (by
    intro F
    obtain ⟨h,a⟩ := sample F
    obtain ⟨l,hl,lo⟩ := extreme M (.inl rfl) (.inr rfl) h F
    obtain ⟨m,hm,ml⟩ := middle M (.inl rfl) (.inl hl)
    exact ⟨l,h,m,⟨reverseRed M (.inl hl),hm,ml,lo,fun x i ↦ (a x i).2⟩,trivial,a⟩)
  obtain ⟨Q,up,supply⟩ := extract ind (fun l ↦ ¬ W l) (by
    intro F
    obtain ⟨h,a⟩ := sample F
    obtain ⟨l,hl,out,lo⟩ := P.lowOutside h (.inl rfl) F
    obtain ⟨m,hm,ml⟩ := middle M (.inl rfl) (.inl hl)
    exact ⟨l,h,m,⟨reverseRed M (.inl hl),hm,ml,lo,fun x i ↦ (a x i).2⟩,
      mt (upper l).mpr out,a⟩)
  have wall (E : Finset X) : ∃ h, Q.W h ∧ ∀ x ∈ E, Matches M W x h := by
    obtain ⟨_,h,_,_,_,_,_,a,r,e,_⟩ := cross (W := W) free
      (fun _ _ _ ↦ True) (fun x _ _ m ↦ M.L x m = Q.f x) (by
        intro F
        obtain ⟨l,h,m,ret,n,u⟩ := supply F
        exact ⟨l,h,m,ret,⟨n,trivial⟩,u⟩) E
    rw [e] at r
    refine ⟨h,?_,a⟩
    rcases Q.forward.cover h with l|u|w
    · change Q.f h = 3 at l
      unfold Red at r; omega
    · change Q.f h = 4 at u
      unfold Red at r; omega
    exact w
  obtain ⟨_,_,_,_,_,_,n,_,_,_,w⟩ := cross (W := W) free
    (fun _ _ m ↦ ¬ W m) (fun _ _ _ _ ↦ True) (by
      intro F
      obtain ⟨h,wh,a⟩ := wall F
      obtain ⟨d,r,miss⟩ := Q.wall h wh
      obtain ⟨E,rule⟩ := Q.forward.control r miss
      obtain ⟨l,hl,lo⟩ := extreme M r (.inr rfl) h (E ∪ F)
      have ⟨ll,out,_⟩ := (rule l hl).1 fun x i ↦ lo x (Finset.mem_union_left _ i)
      have red : Red (M.L h l) := hl.symm ▸ r
      obtain ⟨m,hm,ml⟩ := middle M (.inl rfl) red
      exact ⟨l,h,m,⟨reverseRed M red,hm,ml,fun x i ↦ lo x (Finset.mem_union_right _ i),
        fun x i ↦ (a x i).2⟩,⟨mt (up l).mpr out,fun wm ↦
        Q.forward.cut m l ((up m).mpr wm) ll ml⟩,fun x i ↦ ⟨a x i,trivial⟩⟩) ∅
  exact n w

private theorem reflectHalf {x y : ℕ → X} {a b : ℕ}
    (g : HalfGraph (BlueDual.dual M) x y a b) : HalfGraph M x y a (BlueDual.swap b) := by
  have blue (d : ℕ) (r : d = 3 ∨ d = 4) : BlueDual.swap d = 3 ∨ BlueDual.swap d = 4 := by
    rcases r with rfl|rfl <;> decide
  have label (u v d) (e : (BlueDual.dual M).L u v = d) : M.L u v = BlueDual.swap d :=
    (BlueDual.invol _).symm.trans (congrArg BlueDual.swap e)
  have chain (z) (c : BlueChain (BlueDual.dual M) z) : BlueChain M z := by
    obtain ⟨d,r,t⟩ := c
    exact ⟨_,blue d r,fun i j h ↦ label _ _ _ (t i j h)⟩
  exact ⟨chain _ g.left,chain _ g.right,g.red,blue b g.blue,
    fun i j h ↦ (label _ _ _ (g.early i j h)).trans (BlueDual.fixed g.red),
    fun i j h ↦ label _ _ _ (g.late i j h)⟩

/-- If all tested points outside an independent limit see its realizations
in one fixed blue direction, the representation contains a red half-graph. -/
theorem halfOfOneSided [Nonempty X] (ind : Independent M W) {b : ℕ} (blue : b = 3 ∨ b = 4)
    (sample : ∀ F : Finset X, ∃ h, ∀ x ∈ F,
      (W x ↔ Red (M.L x h)) ∧ (Red (M.L x h) ∨ M.L x h = b)) :
    ∃ x y a c, HalfGraph M x y a c := by
  by_contra! free
  rcases blue with rfl|rfl
  · exact impossible ind free sample
  have dual : Independent (BlueDual.dual M) W :=
    fun x y u v r ↦ ind x y u v ((BlueDual.red _).mp r)
  apply impossible dual (fun x y a c g ↦ free x y a _ (reflectHalf g))
  intro F
  obtain ⟨h,test⟩ := sample F
  refine ⟨h,fun x i ↦ ?_⟩
  obtain ⟨eq,s⟩ := test x i
  exact ⟨eq.trans (BlueDual.red _).symm,
    s.imp (BlueDual.red _).mpr (fun e ↦ by change BlueDual.swap (M.L x h) = 3; rw [e]; rfl)⟩

/-- In the absence of a red half-graph, both blue sides of the column
of any independent limit are populated, regardless of the palette. -/
theorem Limit.partitionOfNoHalf [Nonempty X] (lim : Limit M W) (ind : Independent M W)
    (free : ∀ x y a b, ¬ HalfGraph M x y a b) :
    ∃ f : X → ℕ, (∀ x, W x ↔ Red (f x)) ∧
      (∀ x, f x = 3 ∨ f x = 4 ∨ W x) ∧
      (∀ x y, f x = 4 → f y = 3 → M.L x y ≠ 3) ∧
      (∀ q, f q = 3 → ¬ W q) ∧ (∀ q, f q = 4 → ¬ W q) ∧
      ∃ x u y, f x = 3 ∧ f u = 4 ∧ W y := by
  classical
  obtain ⟨f,eq,cov,cut,_,_,sample⟩ := lim.column ind
  have both (d : ℕ) (blue : d = 3 ∨ d = 4) : ∃ x, f x = d := by
    by_contra! none
    obtain ⟨x,y,a,b,g⟩ := halfOfOneSided ind (b := 7-d) (by omega) (by
      intro F
      obtain ⟨h,_,_,e⟩ := sample F
      refine ⟨h,fun x i ↦ ?_⟩
      rw [e x i]
      exact ⟨eq x,by have := cov x; have := none x; unfold Red at *; omega⟩)
    exact free x y a b g
  obtain ⟨x,lo⟩ := both 3 (.inl rfl)
  obtain ⟨u,hi⟩ := both 4 (.inr rfl)
  obtain ⟨E,_,dom⟩ := dominatingAway M ∅
  obtain ⟨h,_,_,e⟩ := sample E
  obtain ⟨y,i,r⟩ := dom h
  have wy := (eq y).mpr (by rw [← e y i]; exact reverseRed M r)
  refine ⟨f,eq,fun q ↦ by rw [eq]; exact cov q,cut,?_,?_,x,u,y,lo,hi,wy⟩
  all_goals
    intro q t w
    have := (eq q).mp w
    unfold Red at this
    omega

end RACatalog.S0N2.RA79.PageCover
