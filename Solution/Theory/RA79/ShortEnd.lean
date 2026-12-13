/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FiniteNeighbours
public import Solution.Theory.RA79.ActiveColours

/-! # A proposed end of size four -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X}

/-- The four vertices are I,H,J,R. The first two edges are used by
triangles to the other end and point successively in direction s. -/
structure ShortEnd (G : Diagram M) (s : Prop) (b : ℕ) (I H J R : Vertex M) : Prop where
  blue : Blue b
  sm : Set.Finite {W : Vertex M | W.EndAt b}
  i : I.EndAt b
  h : H.EndAt b
  j : J.EndAt b
  r : R.EndAt b
  all : ∀ V : Vertex M, V.EndAt b → V = I ∨ V = H ∨ V = J ∨ V = R
  ih : Arc G s I H
  hj : Arc G s H J
  hr : ¬ H.Adj R
  ir : I.Adj R
  jr : J.Adj R
  ij : I ≠ J
  ne : H ≠ R
  left : ∃ A : Vertex M, A.EndAt (7 - b) ∧ A.Adj I ∧ A.Adj H
  right : ∃ A : Vertex M, A.EndAt (7 - b) ∧ A.Adj H ∧ A.Adj J

end RACatalog.S0N2.RA79.PageCover.Vertex
