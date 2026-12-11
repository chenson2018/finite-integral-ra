/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Charts4
public import Solution.Catalog.Atoms5.S4N0.RA2997.Charts5
public import Solution.Catalog.Atoms5.S4N0.RA2997.Charts6
public import Solution.Catalog.Atoms5.S4N0.RA2997.Charts7
public import Solution.Catalog.Atoms5.S4N0.RA2997.Charts8
public import Solution.Catalog.Atoms5.S4N0.RA2997.Charts9
public import Solution.Catalog.Atoms5.S4N0.RA2997.Charts10
import Mathlib.Tactic.IntervalCases

/-!
# Every point of a representation of $2997_{3013}$ is hard

For each number of far points from 4 to 10, by the modules `Charts<f>`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The points with any number of far points are hard. -/
theorem covered : ∀ f, 4 ≤ f → f ≤ 10 → Covered f := by
  intro f lo hi
  interval_cases f
  · exact covered4
  · exact covered5
  · exact covered6
  · exact covered7
  · exact covered8
  · exact covered9
  · exact covered10

end RACatalog.S4N0.RA2997
