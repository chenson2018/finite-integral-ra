/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IsolatedSupport

/-! # Passing a finite cover by signed targets to a generic point -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {P Q H L U S : Ultrafilter X}
  {i : Vertex M b} {j : Vertex M (7 - b)}

/-- A finite list supplying all ordinary points also supplies a generic point. -/
theorem Supports.some_index {I : Type*} [Finite I] (v : I → Vertex M b)
    (all : ∀ x : X, ∃ t, Supports M (pure x) (v t) d) (P : Ultrafilter X) :
    ∃ t, Supports M P (v t) d :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall all)

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
