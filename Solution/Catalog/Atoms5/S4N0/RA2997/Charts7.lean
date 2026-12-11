/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Census7
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board7_32
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board7_37

/-!
# The charts of $2997_{3013}$ on 7 far points

Of the 70 graphs of the census on 7 vertices, 46 are not `Good` (`Bounded2997.goodChart`),
22 are hard charts (`Bounded2997.charts`), and the charts by the others are impossible by
boards.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- Each graph of the census on 7 vertices is not `Good`, or hard, or refuted by a board. -/
theorem sorted7 : allN 70 (fun j => !decide (Good 7 (graphs7.read j)) ||
    charts.contains (7, graphs7.read j) || [32, 37].contains j) = true := by
  decide +kernel

/-- The points with 7 far points are hard. -/
theorem covered7 : Covered 7 :=
  covered_of census7 fun j hj {X} _ R x chart => by
    have q := allN_ok sorted7 hj
    simp only [decide_eq_true (goodChart R x chart), Bool.not_true, Bool.false_or, Bool.or_eq_true,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at q
    rcases q with q | q
    · exact ⟨7, _, q, ⟨chart⟩⟩
    · rcases q with rfl | rfl
      · exact (absent7_32 chart).elim
      · exact (absent7_37 chart).elim

end RACatalog.S4N0.RA2997
