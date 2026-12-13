/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Bridge

/-! # Signs of triangles through an internal contact -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C : Vertex M}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free

theorem Diagram.stepArrow (G : Diagram M) (ab : A.Adj B) (bc : B.Adj C) (ac : A.Adj C)
    (t : G.arrow A B) : G.arrow B C ∧ G.arrow C A :=
  ⟨(G.cycSign bc (ab.symm free) (ac.symm free)).mpr ((G.reverse ab).mp t),
    (G.reverse (ac.symm free)).mpr ((G.cycSign ab ac bc).mp t)⟩

private theorem Inside.otherSign {d : ℕ} (i : A.Inside B d) (r : Red d) (G : Diagram M)
    (ac : A.Adj C) (bc : B.Adj C) : G.label B C ≠ d := by
  intro e
  have h := (G.forceEdge free (i.adjacent.symm free) (ac.symm free) bc).fromLimit B.property
  rw [e] at h
  exact Inside.opposed free i h r

theorem Inside.arrow (i : A.Inside B 1) (G : Diagram M) (ac : A.Adj C) (bc : B.Adj C) :
    G.arrow B A :=
  (G.cycSign (i.adjacent.symm free) bc ac).mpr (i.otherSign free (.inl rfl) G ac bc)

theorem Inside.reverseArrow (i : A.Inside B 2) (G : Diagram M) (ac : A.Adj C) (bc : B.Adj C) :
    G.arrow A B := by
  have t : G.arrow B C := ((G.red _ _).mp bc).resolve_right (i.otherSign free (.inr rfl) G ac bc)
  exact (G.reverse i.adjacent).mpr ((G.cycSign bc (i.adjacent.symm free) (ac.symm free)).mp t)

end RACatalog.S0N2.RA79.PageCover.Vertex
