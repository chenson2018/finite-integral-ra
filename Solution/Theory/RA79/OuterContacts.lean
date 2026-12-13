/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndDegrees

/-! # Actual red contacts when the opposite neighbours are independent -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C H : Vertex M} {b d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

/-- Every point of the intersection has a prescribed role inside B. -/
theorem Inside.role (i : B.Inside C d) (r : Red d) {x z : X}
    (bx : B.val x) (bz : B.val z) (cz : C.val z) : M.L x z ≠ d := by
  classical
  intro e
  obtain ⟨y,_,⟨cy,t,ct,g⟩,u⟩ := i {x,z}
  have q := (cyc r e ((u x (by simp)).mp bx) ((u z (by simp)).mp bz)).2
  have w := rev r q
  obtain ⟨k,s,f⟩ := C.property.allFrom.block y cy
  have := f t ct
  have := f z cz
  unfold Red at r s
  omega

/-- The opposite end neighbours of A have no edges among themselves. -/
def EmptyLink (A : Vertex M) (b : ℕ) :=
  ∀ B H : Vertex M, B.EndAt b → H.EndAt b → A.Adj B → A.Adj H → ¬ B.Adj H

include free in
theorem EmptyLink.middle (n : A.EmptyLink b) (blue : Blue b) (a : A.EndAt (7 - b))
    (l : B.EndAt b) (ab : A.Adj B) : ∃ C, Mid B A C (7 - b) := by
  rcases oneMid free blue a l ab with ⟨_,m⟩|m
  · obtain ⟨V,v,av,dv⟩ := m.openTriangle free blue a
    exact (n B V l v ab av dv).elim
  exact m

end RACatalog.S0N2.RA79.PageCover.Vertex
