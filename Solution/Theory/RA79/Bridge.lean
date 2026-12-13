/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndEdges
public import Solution.Theory.RA79.FullLinks

/-! # A return with nonadjacent end limits -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X}

/-- The endpoints can be realized simultaneously by a red pair of
sign d even though the limits are nonadjacent. The blue direction b
runs from the second endpoint back to the first via the middle. -/
structure Bridge (A B C : Vertex M) (b d : ℕ) : Prop where
  miss : ¬ A.Adj B
  cover : ∀ x, A.val x ∨ B.val x ∨ C.val x
  first : A.Inside C d
  second : B.Inside C (3 - d)
  order : ∀ u v, ¬ B.val u → ¬ C.val u → ¬ A.val v → ¬ C.val v → M.L v u ≠ b
  sample : ∀ F : Finset X, ∃ l ∉ F, ∃ h ∉ F, ∃ w ∉ F,
    M.L l h = d ∧ M.L h w = b ∧ M.L w l = b ∧
    ∀ x ∈ F, (A.val x ↔ Red (M.L x l)) ∧ (B.val x ↔ Red (M.L x h)) ∧
      (C.val x ↔ Red (M.L x w))

end RACatalog.S0N2.RA79.PageCover.Vertex
