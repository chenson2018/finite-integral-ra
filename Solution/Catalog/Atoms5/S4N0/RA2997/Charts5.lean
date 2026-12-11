/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Census
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board5_0
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board5_4
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board5_5

/-!
# The charts of $2997_{3013}$ on 5 far points

Of the 13 graphs of the census on 5 vertices, 10 are not `Good` (`Bounded2997.goodChart`),
0 are hard charts (`Bounded2997.charts`), and the charts by the others are impossible by
boards.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- Each graph of the census on 5 vertices is not `Good`, or hard, or refuted by a board. -/
theorem sorted5 : allN 13 (fun j => !decide (Good 5 (graphs5.read j)) ||
    charts.contains (5, graphs5.read j) || [0, 4, 5].contains j) = true := by
  decide +kernel

/-- The points with 5 far points are hard. -/
theorem covered5 : Covered 5 :=
  covered_of census5 fun j hj {X} _ R x chart => by
    have q := allN_ok sorted5 hj
    simp only [decide_eq_true (goodChart R x chart), Bool.not_true, Bool.false_or, Bool.or_eq_true,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at q
    rcases q with q | q
    · exact ⟨5, _, q, ⟨chart⟩⟩
    · rcases q with rfl | rfl | rfl
      · exact (absent5_0 chart).elim
      · exact (absent5_4 chart).elim
      · exact (absent5_5 chart).elim

end RACatalog.S4N0.RA2997
