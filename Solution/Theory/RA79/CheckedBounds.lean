/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CheckedForest
public import Solution.Theory.RA79.PathTreeBound
public import Solution.Theory.RA79.PathSides
public import Solution.Theory.RA79.PathTerminal

/-!
# Bounds for the forest of classes of probes

These bounds concern the quotient graph. The represented base itself is
allowed to be infinite.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {b : ℕ}

theorem forest_bounds [Nonempty X] (M : code.Rep X) (k : Blue b) :
    Nat.card (Node M b) ≤ 27 ∧ Nat.card (Vertex M b) ≤ 15 ∧
    Nat.card (Vertex M (7 - b)) ≤ 15 :=
  ⟨node_bound k (no_six M k),vertex_bound k (no_six M k),
    vertex_bound (br k) (no_six M (br k))⟩

/-- In this ordering the extra leaf, if present, follows the path
and is adjacent to the fourth vertex of the path. -/
theorem forest_shapes (M : code.Rep X) (k : Blue b) (c : Part M b) :
    ∃ m extra v, PathOrder c m extra v ∧ (Single c ↔ m = 2) ∧
      (m = 2 ∨ 5 ≤ m) ∧ m ≤ 8 ∧ (extra = true → 7 ≤ m) := by
  have no := no_six M k
  obtain ⟨m,extra,v,a⟩ := component_order k no c
  exact ⟨m,extra,v,a,a.single k no,a.shapes k no⟩

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
