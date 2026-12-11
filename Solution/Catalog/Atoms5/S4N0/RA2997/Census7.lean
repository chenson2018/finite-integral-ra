/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Census6
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census7.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census7.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census7.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census7.Part3

/-!
# The census of far graphs on 7 vertices for $2997_{3013}$

The census on 7 vertices, by the certificates of the parts `Census7.Part<q>`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The census on 7 vertices. -/
theorem census7 : Universal graphs7 70 7 :=
  Universal.growPass census6 fun i hi =>
    if h : i < 10 then pass_of pages7_0 0 10 pages7_0_ok i (by omega) (by omega) else
    if h : i < 20 then pass_of pages7_1 10 10 pages7_1_ok i (by omega) (by omega) else
    if h : i < 30 then pass_of pages7_2 20 10 pages7_2_ok i (by omega) (by omega) else
    pass_of pages7_3 30 2 pages7_3_ok i (by omega) (by omega)

end RACatalog.S4N0.RA2997
