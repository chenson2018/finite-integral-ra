/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ForcedCentre
public import Solution.Theory.RA79.EndLink
public import Solution.Theory.RA79.Chromatic

/-! # Adjacent limits shared by both ends force a five-colouring -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D : Vertex M} {b : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- When the endpoints are exchanged but the blue direction stays fixed,
nonadjacent middles would have representatives in opposite exclusive
parts with incompatible orders. -/
theorem Mid.crossed (blue : Blue b) (m : Mid A B C b) (n : Mid B A D b) : C.Adj D := by
  classical
  by_contra cd
  have dc : ¬ D.Adj C := fun e ↦ cd (e.symm free)
  obtain ⟨G⟩ := diagram free A
  obtain ⟨f,o,_,e⟩ := G.sample {A,B,C,D}
  have c := o C (by simp)
  have d := o D (by simp)
  have bc := mt (c B (by simp)).mp (m.disjoint free m).1
  have ad := mt (d A (by simp)).mp (n.disjoint free n).1
  have cb := mt (c C (by simp)).mp (irreflexive free C)
  have da := mt (d D (by simp)).mp (irreflexive free D)
  have u := m.order (f C) (f D) bc cb ad (mt (d C (by simp)).mp dc)
  have v := n.order (f D) (f C) ad da bc (mt (c D (by simp)).mp cd)
  have ne : f C ≠ f D := fun h ↦ ad (h ▸ (c A (by simp)).mpr (m.right.symm free))
  have nr : ¬ Red (M.L (f C) (f D)) := by
    rw [e C (by simp) D (by simp)]
    exact mt (G.red C D).mpr cd
  have w : M.L (f C) (f D) ≠ 7-b := fun h ↦ u ((flip M (br blue) h).trans (bd blue))
  have z := mt (M.eq_zero_iff _ _).mp ne
  have lt : M.L (f C) (f D) < 5 := M.lt _ _
  unfold Red at nr
  rcases blue with rfl|rfl <;> omega

include free in
theorem sharedOutside (a : A.EndAt 4) (a' : A.EndAt 3) (l : B.EndAt 4) (l' : B.EndAt 3)
    (ab : A.Adj B) : Independent M (fun x ↦ ¬ A.val x ∧ ¬ B.val x) := by
  obtain ⟨_,_,D,blue,m,n,_⟩ := sharedEnds free a a' l l' ab
  have ind := From.independentIntersection (m.crossed free blue n) D.property
  have h (x) (u : ¬ A.val x ∧ ¬ B.val x) :=
    And.intro (((m.centre.cover x).resolve_left u.1).resolve_left u.2)
      (((n.centre.cover x).resolve_left u.2).resolve_left u.1)
  exact fun x y u v ↦ ind x y (h x u) (h y v)

include free in
theorem fiveOfSharedEnds (a : A.EndAt 4) (a' : A.EndAt 3) (l : B.EndAt 4) (l' : B.EndAt 3)
    (ab : A.Adj B) : Colourable M 5 := by
  obtain ⟨k,h⟩ := palette M A.property.allFrom.block B.property.allFrom.block (fun _ ↦ (0 : Fin 1))
  refine ⟨k,fun x y r e ↦ ?_⟩
  obtain ⟨u,v,s,t,_⟩ := h x y r e
  exact sharedOutside free a a' l l' ab x y ⟨u,v⟩ ⟨s,t⟩ r

end RACatalog.S0N2.RA79.PageCover.Vertex
