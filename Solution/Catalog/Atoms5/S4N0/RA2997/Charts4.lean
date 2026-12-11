/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Census
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board4_4

/-!
# The charts of $2997_{3013}$ on 4 far points

Of the 7 graphs of the census on 4 vertices, 6 are not `Good` (`Bounded2997.goodChart`),
0 are hard charts (`Bounded2997.charts`), and the charts by the others are impossible by
boards.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- Each graph of the census on 4 vertices is not `Good`, or hard, or refuted by a board. -/
theorem sorted4 : allN 7 (fun j => !decide (Good 4 (graphs4.read j)) ||
    charts.contains (4, graphs4.read j) || [4].contains j) = true := by
  decide +kernel

/-- The points with 4 far points are hard. -/
theorem covered4 : Covered 4 :=
  covered_of census4 fun j hj {X} _ R x chart => by
    have q := allN_ok sorted4 hj
    simp only [decide_eq_true (goodChart R x chart), Bool.not_true, Bool.false_or, Bool.or_eq_true,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at q
    rcases q with q | q
    · exact ⟨4, _, q, ⟨chart⟩⟩
    · rcases q with rfl
      · exact (absent4_4 chart).elim

end RACatalog.S4N0.RA2997
