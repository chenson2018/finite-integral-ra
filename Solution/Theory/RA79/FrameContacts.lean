/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.UniversalLimit

/-!
# Cofinal blue comparisons across a frame of 79₈₃

If x in the lower side lacks arbitrarily high blue successors in the
upper side, any finite sample of its lower red neighbours has common
arbitrarily high blue successors there. These successors see x in red,
and can be taken to complete one fixed edge between x and the wall.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P : Frame M)

/-- Upper blue successors can be chosen high over every finite sample. -/
def CofinalUpper (x : X) :=
  ∀ F : Finset X, ∃ h, P.forward.H h ∧ M.L x h = 3 ∧ Extreme M F 3 h

/-- Lower blue predecessors can be chosen low over every finite sample. -/
def CoinitialLower (x : X) :=
  ∀ F : Finset X, ∃ l, P.forward.L l ∧ M.L x l = 4 ∧ Extreme M F 4 l

private theorem reverseNe {x y} (r : Red (M.L x y)) : M.L y x ≠ M.L x y := by
  rw [M.L_conv sound.lawful x y]
  rcases r with e|e <;> rw [e] <;> decide

/-- At any red neighbour of x the sign towards x is realized arbitrarily
high in the wall. This holds regardless of the class of either endpoint. -/
theorem wallOfNotCofinal {x i} (n : ¬ P.CofinalUpper x) (r : Red (M.L i x))
    (F : Finset X) :
    ∃ w, P.W w ∧ M.L i w = M.L i x ∧ M.L x w = 3 ∧ Extreme M F 3 w := by
  classical
  unfold CofinalUpper at n
  push Not at n
  obtain ⟨E,bad⟩ := n
  obtain ⟨w,iw,out,hi⟩ := P.highOutside i r (insert x (F ∪ E))
  have xw := (hi x (by simp)).resolve_left (comparable M r rfl iw)
  exact ⟨w,((P.forward.cover w).resolve_left out).resolve_left
    (fun hh ↦ bad w hh xw (fun _ m ↦ hi _ (by simp [m]))),iw,xw,
    fun _ m ↦ hi _ (by simp [m])⟩

/-- Every edge from x to a wall point i has arbitrarily high cyclic
completers in H. They lie above any prescribed finite subset of the
signed red neighbourhood of x opposite to i. -/
theorem highCompletions {x i} (n : ¬ P.CofinalUpper x) (wi : P.W i)
    (r : Red (M.L i x)) (F : Finset X) :
    ∃ h, P.forward.H h ∧ M.L x h = M.L i x ∧ M.L h i = M.L i x ∧ Extreme M F 3 h ∧
      ∀ y ∈ F, M.L x y = M.L i x → M.L y h = 3 := by
  classical
  obtain ⟨w,ww,iw,_⟩ := P.wallOfNotCofinal n r ∅
  obtain ⟨d,rd,miss⟩ := P.wall i wi
  have di : d = M.L x i := by
    have := miss w ww
    have := reverseRed M r
    have := reverseNe r
    unfold Red at *
    omega
  obtain ⟨D,rule⟩ := P.forward.control rd miss
  unfold CofinalUpper at n
  push Not at n
  obtain ⟨E,bad⟩ := n
  obtain ⟨h,ih,top⟩ := extreme M rd (.inl rfl) i (insert x (F ∪ E ∪ D))
  have hh := ((rule h ih).2 fun _ m ↦ top _ (by simp [m])).1
  have xh := (top x (by simp)).resolve_right fun e ↦ bad h hh e (fun _ m ↦ top _ (by simp [m]))
  have ne : M.L x h ≠ M.L x i := fun e ↦ comparable M xh e.symm rfl (ih.symm ▸ rd)
  have eq : M.L x h = M.L i x := by
    have := reverseNe r
    unfold Red at *
    omega
  refine ⟨h,hh,eq,?_,fun _ m ↦ top _ (by simp [m]),fun y m e ↦
    (top y (by simp [m])).resolve_left (comparable M r e eq)⟩
  rw [M.L_conv sound.lawful i h,ih,di,← M.L_conv sound.lawful x i]

/-- For a point of either side, one fixed wall edge suffices for every
finite sample of the red neighbours on its own side. -/
theorem cofinalNeighbours {x} {A : X → Prop}
    (side : A = P.forward.L ∨ A = P.forward.H) (ax : A x) (n : ¬ P.CofinalUpper x) :
    ∃ i, P.W i ∧ Red (M.L i x) ∧ ∀ F : Finset X,
      ∃ h, P.forward.H h ∧ M.L x h = M.L i x ∧ M.L h i = M.L i x ∧ Extreme M F 3 h ∧
        ∀ y ∈ F, A y → Red (M.L x y) → M.L y h = 3 := by
  obtain ⟨d,rd,miss⟩ := (show Block M A by
    rcases side with rfl|rfl
    · exact P.forward.low
    exact P.forward.high) x ax
  have pick : ∃ i, P.W i ∧ M.L x i = d := by
    rcases side with rfl|rfl
    · obtain ⟨i,wi,_,_,e⟩ := (exclusiveContacts M P.forward.cover
        (P.forward.noHigh x) (P.forward.noWall x) rd miss).2
      exact ⟨i,wi,e⟩
    have cov (t) : P.forward.H t ∨ P.forward.L t ∨ P.W t := by
      have := P.forward.cover t
      tauto
    obtain ⟨i,wi,_,_,e⟩ := (exclusiveContacts M cov
      (P.forward.noLow x) (P.forward.noWall x) rd miss).2
    exact ⟨i,wi,e⟩
  obtain ⟨i,wi,xi⟩ := pick
  have rx : Red (M.L x i) := xi.symm ▸ rd
  have r := reverseRed M rx
  refine ⟨i,wi,r,fun F ↦ ?_⟩
  obtain ⟨h,hh,xh,hi,e,all⟩ := P.highCompletions n wi r F
  refine ⟨h,hh,xh,hi,e,fun y m ay xy ↦ all y m ?_⟩
  have := reverseNe rx
  have := miss y ay
  unfold Red at *
  omega

theorem independentNotCofinal {A : X → Prop} (side : A = P.forward.L ∨ A = P.forward.H) :
    Independent M (fun x ↦ A x ∧ ¬ P.CofinalUpper x) := by
  classical
  rintro x y ⟨ax,nx⟩ ⟨ay,ny⟩ xy
  obtain ⟨_,_,_,all⟩ := P.cofinalNeighbours side ax nx
  apply ny
  intro F
  obtain ⟨h,hh,_,_,e,t⟩ := all (insert y F)
  exact ⟨h,hh,t _ (by simp) ay xy,fun _ m ↦ e _ (Finset.mem_insert_of_mem m)⟩

private theorem lowOfDual {h} (a : (BlueDual.reflect P).forward.H h) :
    P.forward.L h := by
  change BlueDual.swap (P.f h) = 4 at a
  exact (BlueDual.invol _).symm.trans (congrArg BlueDual.swap a)

/-- Reversing blue gives the analogous conclusion for predecessors. -/
theorem coinitialNeighbours {x} {A : X → Prop}
    (side : A = P.forward.L ∨ A = P.forward.H) (ax : A x) (n : ¬ P.CoinitialLower x) :
    ∃ i, P.W i ∧ Red (M.L i x) ∧ ∀ F : Finset X,
      ∃ l, P.forward.L l ∧ M.L x l = M.L i x ∧ M.L l i = M.L i x ∧ Extreme M F 4 l ∧
        ∀ y ∈ F, A y → Red (M.L x y) → M.L y l = 4 := by
  have s : A = (BlueDual.reflect P).forward.L ∨ A = (BlueDual.reflect P).forward.H := by
    rcases side with rfl|rfl
    · right
      funext z
      exact propext ⟨fun h ↦ congrArg BlueDual.swap (show P.f z = 3 from h),P.lowOfDual⟩
    exact .inl (funext fun z ↦ propext (BlueDual.low P z).symm)
  have flip3 {a b} (e : (BlueDual.dual M).L a b = 3) : M.L a b = 4 :=
    (BlueDual.invol _).symm.trans (congrArg BlueDual.swap e)
  have lo {F l} (e : Extreme (BlueDual.dual M) F 3 l) : Extreme M F 4 l :=
    fun _ m ↦ (e _ m).imp (BlueDual.red _).mp flip3
  have b : ¬ (BlueDual.reflect P).CofinalUpper x := by
    intro u
    apply n
    intro F
    obtain ⟨l,hl,xl,e⟩ := u F
    exact ⟨l,P.lowOfDual hl,flip3 xl,lo e⟩
  obtain ⟨i,wi,r,all⟩ := (BlueDual.reflect P).cofinalNeighbours s ax b
  refine ⟨i,wi,(BlueDual.red _).mp r,fun F ↦ ?_⟩
  obtain ⟨l,hl,xl,li,e,t⟩ := all F
  have eq {a b} (h : (BlueDual.dual M).L a b = (BlueDual.dual M).L i x) :
      M.L a b = M.L i x :=
    (BlueDual.invol _).symm.trans ((congrArg BlueDual.swap h).trans (BlueDual.invol _))
  exact ⟨l,P.lowOfDual hl,eq xl,eq li,lo e,fun y m ay xy ↦
    flip3 (t y m ay ((BlueDual.red _).mpr xy))⟩

theorem independentNotCoinitial {A : X → Prop} (side : A = P.forward.L ∨ A = P.forward.H) :
    Independent M (fun x ↦ A x ∧ ¬ P.CoinitialLower x) := by
  classical
  rintro x y ⟨ax,nx⟩ ⟨ay,ny⟩ xy
  obtain ⟨_,_,_,all⟩ := P.coinitialNeighbours side ax nx
  apply ny
  intro F
  obtain ⟨l,hl,_,_,e,t⟩ := all (insert y F)
  exact ⟨l,hl,t _ (by simp) ay xy,fun _ m ↦ e _ (Finset.mem_insert_of_mem m)⟩

end RACatalog.S0N2.RA79.Frame
