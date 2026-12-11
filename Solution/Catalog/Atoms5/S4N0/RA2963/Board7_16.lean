/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2963.Board7_16.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2963.Census

/-!
# The board 7_16 of $2963_{3013}$ has no model

The board of the chart 16 of the far graphs on 7 vertices has no model, and the chart is
impossible: it gives a frame (`Bounded2963.makeFrame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded Bounded2963

/-- A part of `hints7_16`. -/
def hints7_16_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 136)) (.leaf 0)) (.fork
      (.leaf 130) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 58)) (.fork
      (.leaf 33) (.leaf 98))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 150)) (.leaf 0)) (.fork
      (.leaf 53) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 12)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 38)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 124)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 42)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 68))) (.fork (.fork (.fork (.leaf 0) (.leaf 146)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 22))
      (.fork (.leaf 126) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 114)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 109) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 48)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 140)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 28)
      (.leaf 88))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_2 : Bank ℕ :=
  .fork hints7_16_0 hints7_16_1

/-- A part of `hints7_16`. -/
def hints7_16_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 17)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 78)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 141)) (.leaf 0)) (.fork (.leaf 135)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 63)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 47)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 83))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 43)) (.fork (.leaf 27)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 104) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 119)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 37)) (.fork
      (.leaf 131) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 73))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 93)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 32)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 145)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_5 : Bank ℕ :=
  .fork hints7_16_3 hints7_16_4

/-- A part of `hints7_16`. -/
def hints7_16_6 : Bank ℕ :=
  .fork hints7_16_2 hints7_16_5

/-- A part of `hints7_16`. -/
def hints7_16_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 16)) (.fork (.fork
      (.leaf 156) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 60)) (.fork
      (.leaf 35) (.leaf 100))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 55) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 133) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 14) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 46))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 40))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 111))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 26) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 171)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 70))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 36)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 24)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 161)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 169)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 121)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 50)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 31)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 143)) (.leaf 0)) (.fork (.leaf 30)
      (.leaf 90))) (.fork (.fork (.fork (.leaf 154) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_9 : Bank ℕ :=
  .fork hints7_16_7 hints7_16_8

/-- A part of `hints7_16`. -/
def hints7_16_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 19)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 164)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 21)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 80)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 65)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 138)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 85))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 45)) (.fork (.leaf 4)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 116))))))

/-- A part of `hints7_16`. -/
def hints7_16_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 174)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 166)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 75))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 41)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 159) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 148)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 95)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 151) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 11) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 128) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 9) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_12 : Bank ℕ :=
  .fork hints7_16_10 hints7_16_11

/-- A part of `hints7_16`. -/
def hints7_16_13 : Bank ℕ :=
  .fork hints7_16_9 hints7_16_12

/-- A part of `hints7_16`. -/
def hints7_16_14 : Bank ℕ :=
  .fork hints7_16_6 hints7_16_13

/-- A part of `hints7_16`. -/
def hints7_16_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 137)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 59)) (.fork (.leaf 34)
      (.leaf 99))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 54)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 13)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 39)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 125)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 69))) (.fork (.fork (.fork (.leaf 0) (.leaf 147)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 23))
      (.fork (.leaf 127) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 168)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 115)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 110) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 49)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 29)
      (.leaf 89))) (.fork (.fork (.fork (.leaf 153) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_17 : Bank ℕ :=
  .fork hints7_16_15 hints7_16_16

/-- A part of `hints7_16`. -/
def hints7_16_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 18)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 163)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 79)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 142)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 64)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 84))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 44)) (.fork (.leaf 3)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 105) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 120)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 173)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 132) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 74))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 158) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 94)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 8)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_20 : Bank ℕ :=
  .fork hints7_16_18 hints7_16_19

/-- A part of `hints7_16`. -/
def hints7_16_21 : Bank ℕ :=
  .fork hints7_16_17 hints7_16_20

/-- A part of `hints7_16`. -/
def hints7_16_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 157) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 71))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 77) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 134) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 62)) (.fork
      (.leaf 15) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 82))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 112))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 96)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 103) (.leaf 172)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 118)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 25)) (.fork
      (.leaf 0) (.leaf 72))) (.fork (.fork (.fork (.leaf 0) (.leaf 162)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 86))) (.fork (.fork (.fork (.leaf 0) (.leaf 170)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 122))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 92)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 61)) (.fork
      (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 144)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 155) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_24 : Bank ℕ :=
  .fork hints7_16_22 hints7_16_23

/-- A part of `hints7_16`. -/
def hints7_16_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 20)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 67))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 81))) (.fork (.fork (.fork (.leaf 0) (.leaf 165)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 113)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 108) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 76) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 139)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 56)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 5)
      (.leaf 87))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 117))))))

/-- A part of `hints7_16`. -/
def hints7_16_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 175)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 91)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 167)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 123)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 160) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 149)) (.leaf 0)) (.fork
      (.leaf 52) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 152) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 129) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 57)) (.fork
      (.leaf 10) (.leaf 97)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 66)) (.fork (.leaf 0)
      (.leaf 0))))))

/-- A part of `hints7_16`. -/
def hints7_16_27 : Bank ℕ :=
  .fork hints7_16_25 hints7_16_26

/-- A part of `hints7_16`. -/
def hints7_16_28 : Bank ℕ :=
  .fork hints7_16_24 hints7_16_27

/-- A part of `hints7_16`. -/
def hints7_16_29 : Bank ℕ :=
  .fork hints7_16_21 hints7_16_28

/-- A part of `hints7_16`. -/
def hints7_16_30 : Bank ℕ :=
  .fork hints7_16_14 hints7_16_29

/-- The far neighbours of the far points of the chart 7_16. -/
def slots7_16 : Slots :=
  ⟨(.fork (.fork (.fork (.leaf 2) (.leaf 2)) (.fork (.leaf 1) (.leaf 2))) (.fork (.fork (.leaf 2)
      (.leaf 2)) (.leaf 1))),
    (.fork (.fork (.fork (.leaf 4) (.leaf 0)) (.fork (.leaf 5) (.leaf 0))) (.fork (.fork (.leaf 4)
        (.leaf 2)) (.leaf 5))),
    (.fork (.fork (.fork (.leaf 6) (.leaf 1)) (.fork (.leaf 0) (.leaf 1))) (.fork (.fork (.leaf 6)
        (.leaf 3)) (.leaf 0)))⟩

/-- The first names of the outside neighbours of the far points of the board 7_16. -/
def offsets7_16 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 13) (.leaf 27)) (.fork (.leaf 19) (.leaf 33))) (.fork (.fork
      (.leaf 16) (.leaf 30)) (.leaf 23)))

/-- The names of the board 7_16. -/
def index7_16 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 5 2))) (.leaf
      (.outside 1 0))) (.fork (.leaf (.far 2)) (.leaf (.outside 3 1)))) (.fork (.fork (.leaf
      (.near 3)) (.leaf (.outside 2 1))) (.fork (.leaf (.far 6)) (.leaf (.outside 4 1))))) (.fork
      (.fork (.fork (.fork (.leaf (.near 1)) (.leaf (.outside 6 1))) (.leaf (.outside 1 2))) (.fork
      (.leaf (.far 4)) (.leaf (.outside 3 3)))) (.fork (.fork (.leaf (.far 0)) (.leaf
      (.outside 2 3))) (.fork (.leaf (.outside 0 1)) (.leaf (.outside 5 0)))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf (.near 0)) (.leaf (.outside 6 0))) (.leaf (.outside 1 1))) (.fork
      (.leaf (.far 3)) (.leaf (.outside 3 2)))) (.fork (.fork (.leaf (.near 4)) (.leaf
      (.outside 2 2))) (.fork (.leaf (.outside 0 0)) (.leaf (.outside 4 2))))) (.fork (.fork (.fork
      (.fork (.leaf (.near 2)) (.leaf (.outside 6 2))) (.leaf (.outside 2 0))) (.fork (.leaf
      (.far 5)) (.leaf (.outside 4 0)))) (.fork (.fork (.leaf (.far 1)) (.leaf (.outside 3 0)))
      (.fork (.leaf (.outside 0 2)) (.leaf (.outside 5 1))))))),
    (· + 1), (· + 6), fun i j => offsets7_16.read i + j⟩

/-- The pentagons of the cells of the board 7_16. -/
def hints7_16 : Bank ℕ :=
  hints7_16_30

/-- The board 7_16 has no model. -/
theorem refuted7_16 {X : Type} {R : C.Rep X} (M : board7_16.Model C R) : False :=
  false_of_good (last := 10836)
    (((((((good_zero M db7_16 14).extendTo part7_16_0 (n := 4000) rfl).extendTo part7_16_1
        (n := 6786) rfl).extendTo part7_16_2 (n := 7734) rfl).extendTo part7_16_3
        (n := 9666) rfl).extendTo part7_16_4 (n := 10724) rfl).extendTo part7_16_5 (n := 10837) rfl)
    (by decide +kernel)

/-- The chart 7_16 is impossible. -/
theorem absent7_16 {X : Type} [Fintype X] {R : C.Rep X} (hfive : Five R) {x : X}
    (chart : Chart R x 7 (graphs7.read 16)) : False := by
  obtain ⟨F⟩ := makeFrame hfive chart slots7_16 (by decide +kernel)
  exact refuted7_16 (F.model index7_16 hints7_16 (by decide +kernel)
    (by decide +kernel) (by decide +kernel))

end RACatalog.S4N0.RA2963
