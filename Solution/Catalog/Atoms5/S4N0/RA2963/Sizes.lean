/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2963.Census
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board4_4
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board4_5
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board4_6
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board5_0
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board5_4
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board5_5
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board6_1
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board6_5
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board6_6
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board6_10
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board6_11
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board6_15
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board7_16
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board7_23
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board7_25
public import Solution.Catalog.Atoms5.S4N0.RA2963.Board7_29
import Mathlib.Tactic.IntervalCases

/-!
# The numbers of far points of $2963_{3013}$

Every chart of the far graph of each size is impossible: its vertices do not all have one or two
neighbours (`Bounded2963.goodChart`), or it is refuted by a board, or by its leaves
(`Bounded2963.exclude_leaves`).
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded Bounded2963

/-- No point has 4 far points. -/
theorem size4 : SizeExcluded 4 false :=
  excludeSize census4 fun j hj {X} _ R hfive _ x chart => by
    interval_cases j
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absent4_4 hfive chart
    · exact absent4_5 hfive chart
    · exact absent4_6 hfive chart

/-- No point has 5 far points. -/
theorem size5 : SizeExcluded 5 false :=
  excludeSize census5 fun j hj {X} _ R hfive _ x chart => by
    interval_cases j
    · exact absent5_0 hfive chart
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absent5_4 hfive chart
    · exact absent5_5 hfive chart
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)

/-- No point has 6 far points. -/
theorem size6 : SizeExcluded 6 false :=
  excludeSize census6 fun j hj {X} _ R hfive _ x chart => by
    interval_cases j
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absent6_1 hfive chart
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absent6_5 hfive chart
    · exact absent6_6 hfive chart
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absent6_10 hfive chart
    · exact absent6_11 hfive chart
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absent6_15 hfive chart
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)

/-- No point has 7 far points. -/
theorem size7 : SizeExcluded 7 true :=
  excludeSize census7 fun j hj {X} _ R hfive uni x chart => by
    interval_cases j
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact exclude_leaves hfive (uni rfl) chart ![0, 1, 2, 3] ![4, 5, 6, 6] (by decide +kernel)
        (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact exclude_leaves hfive (uni rfl) chart ![1, 2, 3, 4] ![5, 5, 6, 0] (by decide +kernel)
        (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absent7_16 hfive chart
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact exclude_leaves hfive (uni rfl) chart ![2, 3, 4, 5] ![5, 0, 1, 2] (by decide +kernel)
        (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absent7_23 hfive chart
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absent7_25 hfive chart
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absent7_29 hfive chart
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)
    · exact absurd (goodChart R hfive x chart) (by decide +kernel)

end RACatalog.S4N0.RA2963
