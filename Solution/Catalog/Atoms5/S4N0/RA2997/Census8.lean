/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Census7
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census8.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census8.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census8.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census8.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census8.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census8.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census8.Part6

/-!
# The census of far graphs on 8 vertices for $2997_{3013}$

The census on 8 vertices, by the certificates of the parts `Census8.Part<q>`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The census on 8 vertices. -/
theorem census8 : Universal graphs8 187 8 :=
  Universal.growPass census7 fun i hi =>
    if h : i < 10 then pass_of pages8_0 0 10 pages8_0_ok i (by omega) (by omega) else
    if h : i < 20 then pass_of pages8_1 10 10 pages8_1_ok i (by omega) (by omega) else
    if h : i < 30 then pass_of pages8_2 20 10 pages8_2_ok i (by omega) (by omega) else
    if h : i < 40 then pass_of pages8_3 30 10 pages8_3_ok i (by omega) (by omega) else
    if h : i < 50 then pass_of pages8_4 40 10 pages8_4_ok i (by omega) (by omega) else
    if h : i < 60 then pass_of pages8_5 50 10 pages8_5_ok i (by omega) (by omega) else
    pass_of pages8_6 60 10 pages8_6_ok i (by omega) (by omega)

end RACatalog.S4N0.RA2997
