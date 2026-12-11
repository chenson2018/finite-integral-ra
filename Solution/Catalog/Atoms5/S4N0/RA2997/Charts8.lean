/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Census8
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_16
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_17
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_18
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_22
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_31
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_32
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_43
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_44
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_45
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_52
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_53
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_54
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_56
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_58
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_59
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_67
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_69
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_70
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_80
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_81
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_86
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_87
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_88
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_89
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_92
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_100
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_103
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_105
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_108
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_113
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_115
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_116

/-!
# The charts of $2997_{3013}$ on 8 far points

Of the 187 graphs of the census on 8 vertices, 140 are not `Good` (`Bounded2997.goodChart`),
15 are hard charts (`Bounded2997.charts`), and the charts by the others are impossible by
boards.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- Each graph of the census on 8 vertices is not `Good`, or hard, or refuted by a board. -/
theorem sorted8 : allN 187 (fun j => !decide (Good 8 (graphs8.read j)) ||
    charts.contains
        (8, graphs8.read j) || [16, 17, 18, 22, 31, 32, 43, 44, 45, 52, 53, 54, 56, 58, 59, 67, 69,
        70, 80, 81, 86, 87, 88, 89, 92, 100, 103, 105, 108, 113, 115, 116].contains j) = true := by
  decide +kernel

/-- The points with 8 far points are hard. -/
theorem covered8 : Covered 8 :=
  covered_of census8 fun j hj {X} _ R x chart => by
    have q := allN_ok sorted8 hj
    simp only [decide_eq_true (goodChart R x chart), Bool.not_true, Bool.false_or, Bool.or_eq_true,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at q
    rcases q with q | q
    · exact ⟨8, _, q, ⟨chart⟩⟩
    · rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      · exact (absent8_16 chart).elim
      · exact (absent8_17 chart).elim
      · exact (absent8_18 chart).elim
      · exact (absent8_22 chart).elim
      · exact (absent8_31 chart).elim
      · exact (absent8_32 chart).elim
      · exact (absent8_43 chart).elim
      · exact (absent8_44 chart).elim
      · exact (absent8_45 chart).elim
      · exact (absent8_52 chart).elim
      · exact (absent8_53 chart).elim
      · exact (absent8_54 chart).elim
      · exact (absent8_56 chart).elim
      · exact (absent8_58 chart).elim
      · exact (absent8_59 chart).elim
      · exact (absent8_67 chart).elim
      · exact (absent8_69 chart).elim
      · exact (absent8_70 chart).elim
      · exact (absent8_80 chart).elim
      · exact (absent8_81 chart).elim
      · exact (absent8_86 chart).elim
      · exact (absent8_87 chart).elim
      · exact (absent8_88 chart).elim
      · exact (absent8_89 chart).elim
      · exact (absent8_92 chart).elim
      · exact (absent8_100 chart).elim
      · exact (absent8_103 chart).elim
      · exact (absent8_105 chart).elim
      · exact (absent8_108 chart).elim
      · exact (absent8_113 chart).elim
      · exact (absent8_115 chart).elim
      · exact (absent8_116 chart).elim

end RACatalog.S4N0.RA2997
