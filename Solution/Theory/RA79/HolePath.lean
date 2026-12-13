/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SixContacts
public import Solution.Theory.RA79.FiniteCentre

/-! # Red paths across missing contacts of a centre and its middle -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A I J : Vertex M} {b d : ℕ}
  {f : Vertex M → Fin 3} (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free finite in
/-- Direct the second leg of the red path into the centre. A signed
end at the bend then misses the centre, so it belongs to the same
colour. Its internal edge starts at a realization of the middle. -/
theorem Mid.insideSign (m : Mid I J A b) (blue : Blue b)
    (c : EndColours M (7 - b) f) (i : I.EndAt (7 - b)) (j : J.EndAt b)
    (r : Red d) :
    ∃ R : Vertex M, R.EndAt (7 - b) ∧ f R = f I ∧ A.Inside R d := by
  obtain ⟨R,p,miss,t⟩ := m.insideAtFinite free blue (finite _ (br blue)) r
  exact ⟨R,p,(c.eqOfMiss free i p (by rw [bd blue]; exact .inl ⟨_,_,j,m⟩) miss).symm,t⟩

include free finite in
theorem Mid.insideReverse (m : Mid I J A b) (G : Diagram M) (blue : Blue b)
    (c : EndColours M (7 - b) f) (i : I.EndAt (7 - b)) (j : J.EndAt b) :
    ∃ R : Vertex M, R.EndAt (7 - b) ∧ f R = f I ∧ A.Inside R (G.label I J) :=
  m.insideSign free finite blue c i j ((G.red _ _).mp m.left)

end RACatalog.S0N2.RA79.PageCover.Vertex
