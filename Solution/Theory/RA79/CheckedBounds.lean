/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CheckedForest
public import Solution.Theory.RA79.PathComponent

/-!
# Bounds for the forest of classes of probes

These bounds concern the quotient graph. The represented base itself is
allowed to be infinite.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {b : ℕ}

/-- In this ordering the extra leaf, if present, follows the path
and is adjacent to the fourth vertex of the path. -/
theorem forest_shapes (M : code.Rep X) (k : Blue b) (c : Part M b) :
    ∃ m extra v, PathOrder c m extra v ∧ (Single c ↔ m = 2) ∧
      (m = 2 ∨ 5 ≤ m) ∧ m ≤ 8 ∧ (extra = true → 7 ≤ m) := by
  have no := no_six M k
  obtain ⟨m,extra,v,a⟩ := component_order k no c
  exact ⟨m,extra,v,a,a.single k no,a.shapes k no⟩

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
