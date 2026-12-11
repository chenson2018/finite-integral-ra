/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Census8
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part6
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part10
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part11
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part12
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part13
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part14
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part16
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part17
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9.Part18

/-!
# The census of far graphs on 9 vertices for $2997_{3013}$

The census on 9 vertices, by the certificates of the parts `Census9.Part<q>`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The census on 9 vertices. -/
theorem census9 : Universal graphs9 474 9 :=
  Universal.growPass census8 fun i hi =>
    if h : i < 10 then pass_of pages9_0 0 10 pages9_0_ok i (by omega) (by omega) else
    if h : i < 20 then pass_of pages9_1 10 10 pages9_1_ok i (by omega) (by omega) else
    if h : i < 30 then pass_of pages9_2 20 10 pages9_2_ok i (by omega) (by omega) else
    if h : i < 40 then pass_of pages9_3 30 10 pages9_3_ok i (by omega) (by omega) else
    if h : i < 50 then pass_of pages9_4 40 10 pages9_4_ok i (by omega) (by omega) else
    if h : i < 60 then pass_of pages9_5 50 10 pages9_5_ok i (by omega) (by omega) else
    if h : i < 70 then pass_of pages9_6 60 10 pages9_6_ok i (by omega) (by omega) else
    if h : i < 80 then pass_of pages9_7 70 10 pages9_7_ok i (by omega) (by omega) else
    if h : i < 90 then pass_of pages9_8 80 10 pages9_8_ok i (by omega) (by omega) else
    if h : i < 100 then pass_of pages9_9 90 10 pages9_9_ok i (by omega) (by omega) else
    if h : i < 110 then pass_of pages9_10 100 10 pages9_10_ok i (by omega) (by omega) else
    if h : i < 120 then pass_of pages9_11 110 10 pages9_11_ok i (by omega) (by omega) else
    if h : i < 130 then pass_of pages9_12 120 10 pages9_12_ok i (by omega) (by omega) else
    if h : i < 140 then pass_of pages9_13 130 10 pages9_13_ok i (by omega) (by omega) else
    if h : i < 150 then pass_of pages9_14 140 10 pages9_14_ok i (by omega) (by omega) else
    if h : i < 160 then pass_of pages9_15 150 10 pages9_15_ok i (by omega) (by omega) else
    if h : i < 170 then pass_of pages9_16 160 10 pages9_16_ok i (by omega) (by omega) else
    if h : i < 180 then pass_of pages9_17 170 10 pages9_17_ok i (by omega) (by omega) else
    pass_of pages9_18 180 7 pages9_18_ok i (by omega) (by omega)

end RACatalog.S4N0.RA2997
