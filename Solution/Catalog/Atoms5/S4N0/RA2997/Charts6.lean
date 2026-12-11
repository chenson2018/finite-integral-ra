/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Census6
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_0
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_1
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_2
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_3
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_4
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_5
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_6
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_7
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_8
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_9
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_10
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_11
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_12
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_13
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_15
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_16

/-!
# The charts of $2997_{3013}$ on 6 far points

Of the 32 graphs of the census on 6 vertices, 16 are not `Good` (`Bounded2997.goodChart`),
0 are hard charts (`Bounded2997.charts`), and the charts by the others are impossible by
boards.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- Each graph of the census on 6 vertices is not `Good`, or hard, or refuted by a board. -/
theorem sorted6 : allN 32 (fun j => !decide (Good 6 (graphs6.read j)) ||
    charts.contains
        (6, graphs6.read j) || [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15,
        16].contains j) = true := by
  decide +kernel

/-- The points with 6 far points are hard. -/
theorem covered6 : Covered 6 :=
  covered_of census6 fun j hj {X} _ R x chart => by
    have q := allN_ok sorted6 hj
    simp only [decide_eq_true (goodChart R x chart), Bool.not_true, Bool.false_or, Bool.or_eq_true,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at q
    rcases q with q | q
    · exact ⟨6, _, q, ⟨chart⟩⟩
    · rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      · exact (absent6_0 chart).elim
      · exact (absent6_1 chart).elim
      · exact (absent6_2 chart).elim
      · exact (absent6_3 chart).elim
      · exact (absent6_4 chart).elim
      · exact (absent6_5 chart).elim
      · exact (absent6_6 chart).elim
      · exact (absent6_7 chart).elim
      · exact (absent6_8 chart).elim
      · exact (absent6_9 chart).elim
      · exact (absent6_10 chart).elim
      · exact (absent6_11 chart).elim
      · exact (absent6_12 chart).elim
      · exact (absent6_13 chart).elim
      · exact (absent6_15 chart).elim
      · exact (absent6_16 chart).elim

end RACatalog.S4N0.RA2997
