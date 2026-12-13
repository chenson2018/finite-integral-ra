/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndParts
public import Solution.Theory.RA79.ThreeParts
public import Solution.Theory.RA79.Cones

/-! # Three colours on the two extreme regions -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b : ℕ}
  (free : ∀ x y c d, ¬ HalfGraph M x y c d) (fin : Set.Finite {P | Limit M P})

include free fin in
/-- Every sufficiently extreme point belongs to a cell at that end. -/
theorem endCellTest (blue : Blue b) :
    ∃ F : Finset X, ∀ z, Extreme M F b z →
      ∃ A : Vertex M, A.EndAt b ∧ Cell M A.val z ∧ External M A.val z := by
  classical
  by_contra! bad
  choose z high fail using bad
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨A,_,test⟩ := cluster (fun F x ↦ Red (M.L x (z F))) U
  have pick (F : Finset X) :
      ∃ G, z G ∉ F ∧ ∀ x ∈ F, (A x ↔ Red (M.L x (z G))) ∧
        (Red (M.L x (z G)) ∨ M.L x (z G) = b) := by
    have sub : ∀ᶠ G in (U : Filter (Finset X)), F ⊆ G :=
      (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    obtain ⟨G,s,e⟩ := (sub.and (test F)).exists
    refine ⟨G,fun m ↦ ?_,fun x h ↦ ⟨e x h,high G x (s h)⟩⟩
    have := high G _ (s m)
    rw [M.L_self] at this
    unfold Red at this
    unfold Blue at blue
    omega
  have a : EndLimit M A b := by
    intro F
    obtain ⟨G,t⟩ := pick F
    exact ⟨_,t⟩
  obtain ⟨F,f⟩ := a.limit.cellTest free fin
  have v := a.limit.finiteExceptions
  obtain ⟨G,o,e⟩ := pick (F ∪ v.toFinset)
  have h := f (z G) (fun m ↦ o (Finset.mem_union_left _ m))
    (fun x m ↦ (e x (Finset.mem_union_left _ m)).1)
  exact o (Finset.mem_union_right _ (v.mem_toFinset.mpr (fail G ⟨_,a.limit⟩ a h)))

include free fin in
theorem threeAtEnd [Nonempty X] (blue : Blue b) :
    ∃ F : Finset X, ColoursOn M (Extreme M F b) 3 := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y,e,_⟩ := extreme M (.inl rfl) blue x ∅
  obtain ⟨I,i,_⟩ := privateEnd (M := M) (x := x) (y := y) (.inl e) (br blue)
  obtain ⟨k,_,colour⟩ := Vertex.parts (I := ⟨I,i.limit⟩) free (EndSetup.ofFinite free fin) blue i
  obtain ⟨F,t⟩ := endCellTest free fin blue
  let : Nonempty (Vertex M) := ⟨⟨_,i.limit⟩⟩
  choose! A h using t
  refine ⟨F,k ∘ A,fun u v p q r ↦ (colour _ _ (h u p).1 (h v q).1).mp ?_⟩
  obtain ⟨_,cu,w⟩ := h u p
  obtain ⟨z,o,g⟩ := w _ (rr r)
  exact EndLimit.sameEndEdge free fin (br blue) (by rw [bd blue]; exact (h u p).1)
    (by rw [bd blue]; exact (h v q).1) cu (h v q).2.1 r o g

include free fin in
private theorem chooseEnd {I : Vertex M} (i : I.EndAt b) (F : Finset X) :
    ∃ x, Cell M I.val x ∧ Extreme M F b x ∧ ∀ y ∈ F, I.val y ↔ Red (M.L y x) := by
  classical
  obtain ⟨G,t⟩ := I.property.cellTest free fin
  obtain ⟨x,o,e⟩ := i (F ∪ G)
  exact ⟨x,t _ (fun h ↦ o (Finset.mem_union_right _ h))
    (fun y m ↦ (e y (Finset.mem_union_right _ m)).1),
    fun y m ↦ (e y (Finset.mem_union_left _ m)).2,
    fun y m ↦ (e y (Finset.mem_union_left _ m)).1⟩

include free fin in
/-- A triangle can be realized arbitrarily far out at either end. -/
theorem endTriangle [Nonempty X] (blue : Blue b) (F : Finset X) :
    ∃ x y z, Extreme M F b x ∧ Extreme M F b y ∧ Extreme M F b z ∧
      Red (M.L x y) ∧ Red (M.L y z) ∧ Red (M.L z x) := by
  classical
  obtain ⟨I,J,K,i,j,k,ij,jk,ki⟩ := Vertex.threeParts free (EndSetup.ofFinite free fin) blue
  obtain ⟨x,cx,hx,_⟩ := chooseEnd free fin i F
  obtain ⟨y,cy,hy,u⟩ := chooseEnd free fin j (insert x F)
  obtain ⟨z,_,hz,v⟩ := chooseEnd free fin k (insert x (insert y F))
  exact ⟨x,y,z,hx,fun t m ↦ hy t (by simp [m]),fun t m ↦ hz t (by simp [m]),
    (u _ (by simp)).mp ((cx.2 _ J.property).mpr ij),
    (v _ (by simp)).mp ((cy.2 _ K.property).mpr jk),
    reverseRed M ((v _ (by simp)).mp ((cx.2 _ K.property).mpr (ki.symm free)))⟩

include free fin in
theorem exactThreeAtEnd [Nonempty X] (blue : Blue b) :
    ∃ E : Finset X, ∀ F : Finset X, E ⊆ F →
      ColoursOn M (Extreme M F b) 3 ∧ ¬ ColoursOn M (Extreme M F b) 2 := by
  obtain ⟨E,k,c⟩ := threeAtEnd free fin blue
  refine ⟨E,fun F sub ↦ ⟨⟨k,fun x y h g ↦
    c x y (fun t m ↦ h t (sub m)) (fun t m ↦ g t (sub m))⟩,?_⟩⟩
  rintro ⟨f,p⟩
  obtain ⟨x,y,z,h,u,v,a,l,d⟩ := endTriangle free fin blue F
  have e := p _ _ h u a
  have s := p _ _ u v l
  have t := p _ _ v h d
  omega

end RACatalog.S0N2.RA79.PageCover
