/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board9_271
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board9_285
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board9_286

/-!
# The charts of $2997_{3013}$ on 9 far points

Of the 474 graphs of the census on 9 vertices, 450 are not `Good` (`Bounded2997.goodChart`),
21 are hard charts (`Bounded2997.charts`), and the charts by the others are impossible by
boards.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- Each graph of the census on 9 vertices is not `Good`, or hard, or refuted by a board. -/
theorem sorted9 : allN 474 (fun j => !decide (Good 9 (graphs9.read j)) ||
    charts.contains (9, graphs9.read j) || [271, 285, 286].contains j) = true := by
  decide +kernel

/-- The points with 9 far points are hard. -/
theorem covered9 : Covered 9 :=
  covered_of census9 fun j hj {X} _ R x chart => by
    have q := allN_ok sorted9 hj
    simp only [decide_eq_true (goodChart R x chart), Bool.not_true, Bool.false_or, Bool.or_eq_true,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at q
    rcases q with q | q
    · exact ⟨9, _, q, ⟨chart⟩⟩
    · rcases q with rfl | rfl | rfl
      · exact (absent9_271 chart).elim
      · exact (absent9_285 chart).elim
      · exact (absent9_286 chart).elim

end RACatalog.S4N0.RA2997
