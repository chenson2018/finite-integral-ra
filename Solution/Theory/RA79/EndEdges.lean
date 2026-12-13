/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleCentre

/-! # Edges within each end without finiteness -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B C : Vertex M} {b d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- At every point of a support, take the red direction missing
inside the support. This gives an end limit missing the vertex. -/
theorem avoidAtPoint (blue : Blue b) {x : X} (ax : A.val x) :
    ∃ D : Vertex M, D.EndAt b ∧ D.val x ∧ ¬ D.Adj A := by
  obtain ⟨r,t,n⟩ := A.property.allFrom.block x ax
  obtain ⟨D,h,v,k⟩ := signedEnd (M := M) blue x (rr t)
  refine ⟨D,h,v,fun a ↦ ?_⟩
  obtain ⟨F,f⟩ := D.property.contactTest free A.property
  obtain ⟨y,o,e,g⟩ := k F
  exact n y ((f y o g).mpr a) ((rev (rr t) e).trans (rd t))

include free in
theorem avoidAt (blue : Blue b) (A : Vertex M) :
    ∃ D : Vertex M, D.EndAt b ∧ ¬ D.Adj A := by
  obtain ⟨x,_⟩ := A.property ∅
  let : Nonempty X := ⟨x⟩
  obtain ⟨_,h⟩ := A.property.both.1
  obtain ⟨D,p,_,n⟩ := avoidAtPoint free blue h
  exact ⟨D,p,n⟩

include free in
/-- Each endpoint of a mixed edge has a neighbour at its own end. -/
theorem sameEndNeighbour (blue : Blue b) (a : A.EndAt (7 - b)) (l : B.EndAt b)
    (ab : A.Adj B) : ∃ D : Vertex M, D.EndAt b ∧ B.Adj D := by
  rcases oneMid free blue a l ab with ⟨C,m⟩|⟨C,m⟩
  · classical
    obtain ⟨G⟩ := diagram free A
    obtain ⟨f,h,t,_⟩ := G.sample {A,B,C}
    have obs := h A (by simp)
    obtain ⟨D,p,_,u⟩ := m.leafAtPoint free blue ((obs B (by simp)).mpr ab)
      ((obs C (by simp)).mpr m.right) (t A (by simp) A (by simp))
    exact ⟨D,p,u⟩
  obtain ⟨D,p,n⟩ := avoidAt free blue C
  exact ⟨D,p,Adj.symm free (by_contra fun e ↦ n (m.sameEnd free (br blue)
    (by rwa [bd blue] : D.EndAt (7 - (7 - b))) e))⟩

/-- Complete points at a prescribed end by an extreme neighbour and
a blue return. The two resulting limits work together on all tests. -/
theorem EndAt.returnCover (a : A.EndAt (7 - b)) (blue : Blue b) (r : Red d) :
    ∃ B C : Vertex M, B.EndAt b ∧ (∀ x, A.val x ∨ B.val x ∨ C.val x) ∧
      ∀ F : Finset X, ∃ l ∉ F, ∃ h ∉ F, M.L l h = d ∧
        (∀ x ∈ F, A.val x ↔ Red (M.L x l)) ∧ (∀ x ∈ F, B.val x ↔ Red (M.L x h)) := by
  classical
  choose l lo lt using a
  choose h lh ht using fun F ↦ extreme M r blue (l F) F
  choose w hw wl using fun F ↦ middle M blue (reverseRed M ((lh F).symm ▸ r))
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨B,_,v⟩ := cluster (fun F x ↦ Red (M.L x (h F))) U
  obtain ⟨C,_,z⟩ := cluster (fun F x ↦ Red (M.L x (w F))) U
  have test (F : Finset X) : ∃ G : Finset X, F ⊆ G ∧
      (∀ x ∈ F, B x ↔ Red (M.L x (h G))) ∧ (∀ x ∈ F, C x ↔ Red (M.L x (w G))) :=
    (((eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)).and ((v F).and (z F))).exists
  have out (G) : h G ∉ G := by
    intro m
    have := ht G _ m
    rw [M.L_self] at this
    unfold Blue at blue
    unfold Red at this
    omega
  have endB : EndLimit M B b := by
    intro F
    obtain ⟨G,s,u,_⟩ := test F
    exact ⟨_,fun m ↦ out G (s m),fun x m ↦ ⟨u x m,ht G x (s m)⟩⟩
  have limC : Limit M C := by
    intro F
    obtain ⟨G,s,_,u⟩ := test F
    refine ⟨w G,fun m ↦ ?_,u⟩
    have := (lt G _ (s m)).2
    rw [wl G] at this
    unfold Red at this
    unfold Blue at blue
    omega
  refine ⟨⟨B,endB.limit⟩,⟨C,limC⟩,endB,fun x ↦ ?_,fun F ↦ ?_⟩
  · obtain ⟨G,s,u,v'⟩ := test {x}
    have m := Finset.mem_singleton_self x
    obtain ⟨ax,p⟩ := lt G x (s m)
    change A.val x ∨ B x ∨ C x
    rw [ax,u x m,v' x m]
    by_contra! bad
    exact tri blue ((flip M (br blue) (p.resolve_left bad.1)).trans (bd blue))
      (step M blue ((ht G x (s m)).resolve_left bad.2.1) (hw G) bad.2.2) (wl G)
  obtain ⟨G,s,u,_⟩ := test F
  exact ⟨_,fun m ↦ lo G (s m),_,fun m ↦ out G (s m),lh G,fun x m ↦ (lt G x (s m)).1,u⟩

include free in
/-- In a return whose end limits miss each other, both sampled
points must lie in the middle support. -/
theorem EndAt.returnInside (a : A.EndAt (7 - b)) (blue : Blue b) (r : Red d)
    (no : ∀ B : Vertex M, B.EndAt b → ¬ A.Adj B) :
    ∃ B C : Vertex M, B.EndAt b ∧ (∀ x, A.val x ∨ B.val x ∨ C.val x) ∧
      A.Inside C d ∧ B.Inside C (3 - d) ∧
      ∀ D : Vertex M, A.Adj D → B.Adj D → A.Inside D d := by
  classical
  obtain ⟨B,C,p,cover,t⟩ := a.returnCover blue r
  obtain ⟨E,e⟩ := observe free (Set.toFinite ({A,B} : Set (Vertex M))) A
  obtain ⟨G,g⟩ := observe free (Set.toFinite ({A,B} : Set (Vertex M))) B
  have both (F : Finset X) : ∃ l ∉ F, ∃ h ∉ F, C.val l ∧ C.val h ∧ M.L l h = d ∧
      (∀ x ∈ F, A.val x ↔ Red (M.L x l)) ∧ (∀ x ∈ F, B.val x ↔ Red (M.L x h)) := by
    obtain ⟨l,o,h,u,v,w,y⟩ := t (F ∪ E ∪ G)
    have i := e l (fun m ↦ o (by simp [m])) (fun x m ↦ w x (by simp [m]))
    have j := g h (fun m ↦ u (by simp [m])) (fun x m ↦ y x (by simp [m]))
    have cl := ((cover l).resolve_left (mt (i A (by simp)).mp (irreflexive free A))).resolve_left
      (mt (i B (by simp)).mp (no _ p))
    have ch := ((cover h).resolve_left (fun z ↦ no _ p (((j A (by simp)).mp z).symm free)))
      |>.resolve_left (mt (j B (by simp)).mp (irreflexive free B))
    exact ⟨l,fun m ↦ o (by simp [m]),h,fun m ↦ u (by simp [m]),cl,ch,v,
      fun x m ↦ w x (by simp [m]),fun x m ↦ y x (by simp [m])⟩
  refine ⟨B,C,p,cover,fun F ↦ ?_,?_,?_⟩
  · obtain ⟨l,o,h,_,cl,ch,v,w,_⟩ := both F
    exact ⟨l,o,⟨cl,h,ch,v⟩,w⟩
  · intro F
    obtain ⟨l,_,h,u,cl,ch,v,_,y⟩ := both F
    exact ⟨h,u,⟨ch,l,cl,rev r v⟩,y⟩
  intro D ad bd' F
  obtain ⟨U,u⟩ := A.property.contactTest free D.property
  obtain ⟨V,v⟩ := B.property.contactTest free D.property
  obtain ⟨l,o,h,k,q,w,y⟩ := t (F ∪ U ∪ V)
  have dl := (u l (fun m ↦ o (by simp [m])) (fun x m ↦ w x (by simp [m]))).mpr ad
  have dh := (v h (fun m ↦ k (by simp [m])) (fun x m ↦ y x (by simp [m]))).mpr bd'
  exact ⟨l,fun m ↦ o (by simp [m]),⟨dl,h,dh,q⟩,fun x m ↦ w x (by simp [m])⟩

theorem Inside.adjacent (h : A.Inside B d) : A.Adj B := by
  intro F
  obtain ⟨x,o,m,t⟩ := h F
  exact ⟨x,o,m.1,t⟩

include free in
/-- At the centre of a three-set cover an internal direction from
one leaf forces the same direction back into the other leaf. -/
theorem Inside.acrossCover (h : B.Inside C d) (r : Red d)
    (cover : ∀ x, A.val x ∨ B.val x ∨ C.val x) (ac : A.Adj C) : C.Inside A d := by
  classical
  have n : ¬ C.Inside B d := fun t ↦ Inside.opposed free h t r
  obtain ⟨F,f⟩ := not_forall.mp n
  obtain ⟨E,e⟩ := observe free (Set.toFinite ({A,B} : Set (Vertex M))) C
  have s := C.property.finiteExceptions
  intro T
  obtain ⟨w,o,t⟩ := C.property (F ∪ E ∪ T ∪ s.toFinset)
  have obs := e w (fun m ↦ o (by simp [m])) (fun x m ↦ t x (by simp [m]))
  have ext : External M C.val w := by
    by_contra bad
    exact o (Finset.mem_union_right _ (s.mem_toFinset.mpr bad))
  obtain ⟨p,cp,wp⟩ := ext d r
  have bp : ¬ B.val p := fun u ↦ f ⟨w,fun m ↦ o (by simp [m]),
    ⟨(obs B (by simp)).mpr (h.adjacent.symm free),p,u,wp⟩,fun x m ↦ t x (by simp [m])⟩
  exact ⟨w,fun m ↦ o (by simp [m]),⟨(obs A (by simp)).mpr (ac.symm free),p,
    (cover p).resolve_right (fun u ↦ u.elim bp cp),wp⟩,fun x m ↦ t x (by simp [m])⟩

include free in
/-- With no opposite neighbour, the two signs furnish distinct,
adjacent opposite limits with separate middle supports. -/
theorem EndAt.returnPair (a : A.EndAt (7 - b)) (blue : Blue b)
    (no : ∀ B : Vertex M, B.EndAt b → ¬ A.Adj B) :
    ∃ B H C D : Vertex M, B.EndAt b ∧ H.EndAt b ∧ B.Adj H ∧ ¬ H.Adj C ∧ ¬ B.Adj D ∧
      (∀ x, A.val x ∨ B.val x ∨ C.val x) ∧ (∀ x, A.val x ∨ H.val x ∨ D.val x) ∧
      A.Inside C 1 ∧ B.Inside C 2 ∧ A.Inside D 2 ∧ H.Inside D 1 := by
  obtain ⟨B,C,p,f,ac,bc,u⟩ := a.returnInside free blue (.inl rfl) no
  obtain ⟨H,D,q,g,ad,hd,v⟩ := a.returnInside free blue (.inr rfl) no
  have hc : ¬ H.Adj C := fun h ↦ Inside.opposed free (v C ac.adjacent h)
    (bc.acrossCover free (.inr rfl) f ac.adjacent) (.inr rfl)
  have bD : ¬ B.Adj D := fun h ↦ Inside.opposed free (u D ad.adjacent h)
    (hd.acrossCover free (.inl rfl) g ad.adjacent) (.inl rfl)
  obtain ⟨x,_,o,_⟩ :=
    (observe free (Set.toFinite ({A,B,C} : Set (Vertex M))) H).fromLimit H.property ∅
  have bx := ((f x).resolve_left (fun m ↦ no H q (((o A (by simp)).mp m).symm free)))
    |>.resolve_right (mt (o C (by simp)).mp hc)
  exact ⟨B,H,C,D,p,q,((o B (by simp)).mp bx).symm free,hc,bD,f,g,ac,bc,ad,hd⟩

include free in
/-- There is a red edge among the limits at either prescribed end.
This holds even if there is no mixed edge. -/
theorem edgeAtEachEnd [Nonempty X] (blue : Blue b) :
    ∃ B D : Vertex M, B.EndAt b ∧ D.EndAt b ∧ B.Adj D := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨A,a,_⟩ := signedEnd (M := M) (br blue) x (.inl rfl)
  by_cases h : ∃ B : Vertex M, B.EndAt b ∧ A.Adj B
  · obtain ⟨B,p,ab⟩ := h
    obtain ⟨D,q,t⟩ := sameEndNeighbour free blue a p ab
    exact ⟨B,D,p,q,t⟩
  push Not at h
  obtain ⟨B,D,_,_,p,q,t,_⟩ := a.returnPair free blue h
  exact ⟨B,D,p,q,t⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
