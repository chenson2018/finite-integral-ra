/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Census
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census6.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census6.Part1

/-!
# The census of far graphs on 6 vertices for $2997_{3013}$

The census on 6 vertices, by the certificates of the parts `Census6.Part<q>`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The census on 6 vertices. -/
theorem census6 : Universal graphs6 32 6 :=
  Universal.growPass census5 fun i hi =>
    if h : i < 10 then pass_of pages6_0 0 10 pages6_0_ok i (by omega) (by omega) else
    pass_of pages6_1 10 3 pages6_1_ok i (by omega) (by omega)

end RACatalog.S4N0.RA2997
