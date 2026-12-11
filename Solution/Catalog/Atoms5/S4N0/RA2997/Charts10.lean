/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_673
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_688
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_781
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_824
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_840
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_842
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_851
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_864
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_865
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_867
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_868
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_901
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_902
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_903
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_904
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_906
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_907

/-!
# The charts of $2997_{3013}$ on 10 far points

Of the 1385 graphs of the census on 10 vertices, 1363 are not `Good` (`Bounded2997.goodChart`),
5 are hard charts (`Bounded2997.charts`), and the charts by the others are impossible by
boards.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- Each graph of the census on 10 vertices is not `Good`, or hard, or refuted by a board. -/
theorem sorted10 : allN 1385 (fun j => !decide (Good 10 (graphs10.read j)) ||
    charts.contains
        (10, graphs10.read j) || [673, 688, 781, 824, 840, 842, 851, 864, 865, 867, 868, 901, 902,
        903, 904, 906, 907].contains j) = true := by
  decide +kernel

/-- The points with 10 far points are hard. -/
theorem covered10 : Covered 10 :=
  covered_of census10 fun j hj {X} _ R x chart => by
    have q := allN_ok sorted10 hj
    simp only [decide_eq_true (goodChart R x chart), Bool.not_true, Bool.false_or, Bool.or_eq_true,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at q
    rcases q with q | q
    · exact ⟨10, _, q, ⟨chart⟩⟩
    · rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      · exact (absent10_673 chart).elim
      · exact (absent10_688 chart).elim
      · exact (absent10_781 chart).elim
      · exact (absent10_824 chart).elim
      · exact (absent10_840 chart).elim
      · exact (absent10_842 chart).elim
      · exact (absent10_851 chart).elim
      · exact (absent10_864 chart).elim
      · exact (absent10_865 chart).elim
      · exact (absent10_867 chart).elim
      · exact (absent10_868 chart).elim
      · exact (absent10_901 chart).elim
      · exact (absent10_902 chart).elim
      · exact (absent10_903 chart).elim
      · exact (absent10_904 chart).elim
      · exact (absent10_906 chart).elim
      · exact (absent10_907 chart).elim

end RACatalog.S4N0.RA2997
