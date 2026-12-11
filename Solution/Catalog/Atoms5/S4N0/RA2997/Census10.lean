/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Census9
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part6
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part10
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part11
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part12
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part13
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part14
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part16
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part17
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part19
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part21
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part22
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part24
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part25
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part27
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part28
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part29
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part30
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part31
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part32
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part33
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part34
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part35
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part36
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part37
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part38
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part39
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part40
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part41
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part42
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part43
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part44
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part45
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part46
public import Solution.Catalog.Atoms5.S4N0.RA2997.Census10.Part47

/-!
# The census of far graphs on 10 vertices for $2997_{3013}$

The census on 10 vertices, by the certificates of the parts `Census10.Part<q>`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The census on 10 vertices. -/
theorem census10 : Universal graphs10 1385 10 :=
  Universal.growPass census9 fun i hi =>
    if h : i < 10 then pass_of pages10_0 0 10 pages10_0_ok i (by omega) (by omega) else
    if h : i < 20 then pass_of pages10_1 10 10 pages10_1_ok i (by omega) (by omega) else
    if h : i < 30 then pass_of pages10_2 20 10 pages10_2_ok i (by omega) (by omega) else
    if h : i < 40 then pass_of pages10_3 30 10 pages10_3_ok i (by omega) (by omega) else
    if h : i < 50 then pass_of pages10_4 40 10 pages10_4_ok i (by omega) (by omega) else
    if h : i < 60 then pass_of pages10_5 50 10 pages10_5_ok i (by omega) (by omega) else
    if h : i < 70 then pass_of pages10_6 60 10 pages10_6_ok i (by omega) (by omega) else
    if h : i < 80 then pass_of pages10_7 70 10 pages10_7_ok i (by omega) (by omega) else
    if h : i < 90 then pass_of pages10_8 80 10 pages10_8_ok i (by omega) (by omega) else
    if h : i < 100 then pass_of pages10_9 90 10 pages10_9_ok i (by omega) (by omega) else
    if h : i < 110 then pass_of pages10_10 100 10 pages10_10_ok i (by omega) (by omega) else
    if h : i < 120 then pass_of pages10_11 110 10 pages10_11_ok i (by omega) (by omega) else
    if h : i < 130 then pass_of pages10_12 120 10 pages10_12_ok i (by omega) (by omega) else
    if h : i < 140 then pass_of pages10_13 130 10 pages10_13_ok i (by omega) (by omega) else
    if h : i < 150 then pass_of pages10_14 140 10 pages10_14_ok i (by omega) (by omega) else
    if h : i < 160 then pass_of pages10_15 150 10 pages10_15_ok i (by omega) (by omega) else
    if h : i < 170 then pass_of pages10_16 160 10 pages10_16_ok i (by omega) (by omega) else
    if h : i < 180 then pass_of pages10_17 170 10 pages10_17_ok i (by omega) (by omega) else
    if h : i < 190 then pass_of pages10_18 180 10 pages10_18_ok i (by omega) (by omega) else
    if h : i < 200 then pass_of pages10_19 190 10 pages10_19_ok i (by omega) (by omega) else
    if h : i < 210 then pass_of pages10_20 200 10 pages10_20_ok i (by omega) (by omega) else
    if h : i < 220 then pass_of pages10_21 210 10 pages10_21_ok i (by omega) (by omega) else
    if h : i < 230 then pass_of pages10_22 220 10 pages10_22_ok i (by omega) (by omega) else
    if h : i < 240 then pass_of pages10_23 230 10 pages10_23_ok i (by omega) (by omega) else
    if h : i < 250 then pass_of pages10_24 240 10 pages10_24_ok i (by omega) (by omega) else
    if h : i < 260 then pass_of pages10_25 250 10 pages10_25_ok i (by omega) (by omega) else
    if h : i < 270 then pass_of pages10_26 260 10 pages10_26_ok i (by omega) (by omega) else
    if h : i < 280 then pass_of pages10_27 270 10 pages10_27_ok i (by omega) (by omega) else
    if h : i < 290 then pass_of pages10_28 280 10 pages10_28_ok i (by omega) (by omega) else
    if h : i < 300 then pass_of pages10_29 290 10 pages10_29_ok i (by omega) (by omega) else
    if h : i < 310 then pass_of pages10_30 300 10 pages10_30_ok i (by omega) (by omega) else
    if h : i < 320 then pass_of pages10_31 310 10 pages10_31_ok i (by omega) (by omega) else
    if h : i < 330 then pass_of pages10_32 320 10 pages10_32_ok i (by omega) (by omega) else
    if h : i < 340 then pass_of pages10_33 330 10 pages10_33_ok i (by omega) (by omega) else
    if h : i < 350 then pass_of pages10_34 340 10 pages10_34_ok i (by omega) (by omega) else
    if h : i < 360 then pass_of pages10_35 350 10 pages10_35_ok i (by omega) (by omega) else
    if h : i < 370 then pass_of pages10_36 360 10 pages10_36_ok i (by omega) (by omega) else
    if h : i < 380 then pass_of pages10_37 370 10 pages10_37_ok i (by omega) (by omega) else
    if h : i < 390 then pass_of pages10_38 380 10 pages10_38_ok i (by omega) (by omega) else
    if h : i < 400 then pass_of pages10_39 390 10 pages10_39_ok i (by omega) (by omega) else
    if h : i < 410 then pass_of pages10_40 400 10 pages10_40_ok i (by omega) (by omega) else
    if h : i < 420 then pass_of pages10_41 410 10 pages10_41_ok i (by omega) (by omega) else
    if h : i < 430 then pass_of pages10_42 420 10 pages10_42_ok i (by omega) (by omega) else
    if h : i < 440 then pass_of pages10_43 430 10 pages10_43_ok i (by omega) (by omega) else
    if h : i < 450 then pass_of pages10_44 440 10 pages10_44_ok i (by omega) (by omega) else
    if h : i < 460 then pass_of pages10_45 450 10 pages10_45_ok i (by omega) (by omega) else
    if h : i < 470 then pass_of pages10_46 460 10 pages10_46_ok i (by omega) (by omega) else
    pass_of pages10_47 470 4 pages10_47_ok i (by omega) (by omega)

end RACatalog.S4N0.RA2997
