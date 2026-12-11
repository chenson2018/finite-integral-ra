/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2963.Board6_6.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2963.Census

/-!
# The board 6_6 of $2963_{3013}$ has no model

The board of the chart 6 of the far graphs on 6 vertices has no model, and the chart is
impossible: it gives a frame (`Bounded2963.makeFrame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded Bounded2963

/-- A part of `hints6_6`. -/
def hints6_6_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 73))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 5)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 144)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 70)) (.fork (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 35)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 38)) (.fork
      (.leaf 134) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_6`. -/
def hints6_6_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 31)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 142)) (.leaf 0)) (.fork (.leaf 0) (.leaf 88))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 20) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 85))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 146))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 23)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 123)) (.leaf 0))
      (.fork (.leaf 132) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 91))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 120))))))

/-- A part of `hints6_6`. -/
def hints6_6_2 : Bank ℕ :=
  .fork hints6_6_0 hints6_6_1

/-- A part of `hints6_6`. -/
def hints6_6_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 10) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 136)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 13) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 28) (.leaf 0))) (.fork (.fork (.leaf 78) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 81))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 45)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 127) (.leaf 0)) (.fork (.leaf 0) (.leaf 113))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 110)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 48)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_6`. -/
def hints6_6_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 105) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 55) (.leaf 98))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 41)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 95))) (.fork (.fork (.leaf 129) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 60)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 63)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_6`. -/
def hints6_6_5 : Bank ℕ :=
  .fork hints6_6_3 hints6_6_4

/-- A part of `hints6_6`. -/
def hints6_6_6 : Bank ℕ :=
  .fork hints6_6_2 hints6_6_5

/-- A part of `hints6_6`. -/
def hints6_6_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 75))) (.fork (.fork (.fork (.leaf 0) (.leaf 149)) (.leaf 0)) (.fork (.leaf 8)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 43)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 126) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 40))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 108)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_6`. -/
def hints6_6_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 103) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 53) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 90)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 36)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 147))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 93))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 25)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 125)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 58)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 96))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_6`. -/
def hints6_6_9 : Bank ℕ :=
  .fork hints6_6_7 hints6_6_8

/-- A part of `hints6_6`. -/
def hints6_6_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 141)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 18) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 137)) (.leaf 0)) (.fork (.leaf 0) (.leaf 83))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 15) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 30) (.leaf 0))) (.fork (.fork (.leaf 80) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 131) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 115))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 86))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 50)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 118))))))

/-- A part of `hints6_6`. -/
def hints6_6_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 33)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 100)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 46)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 26) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 68)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 139)) (.leaf 0)) (.fork (.leaf 3) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 65)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_6`. -/
def hints6_6_12 : Bank ℕ :=
  .fork hints6_6_10 hints6_6_11

/-- A part of `hints6_6`. -/
def hints6_6_13 : Bank ℕ :=
  .fork hints6_6_9 hints6_6_12

/-- A part of `hints6_6`. -/
def hints6_6_14 : Bank ℕ :=
  .fork hints6_6_6 hints6_6_13

/-- A part of `hints6_6`. -/
def hints6_6_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 74))) (.fork (.fork (.fork (.leaf 0) (.leaf 148)) (.leaf 0)) (.fork (.leaf 51)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 11) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 145)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 116)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 56)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 42)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 39)) (.fork
      (.leaf 135) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 107))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_6`. -/
def hints6_6_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 102) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 52) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 89)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 92))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 24)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 124)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 57)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_6`. -/
def hints6_6_17 : Bank ℕ :=
  .fork hints6_6_15 hints6_6_16

/-- A part of `hints6_6`. -/
def hints6_6_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 17) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 82))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 14) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 29) (.leaf 0))) (.fork (.fork (.leaf 79) (.leaf 0)) (.fork
      (.leaf 21) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 66)) (.fork (.leaf 0) (.leaf 114))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 49)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 101)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 117))))))

/-- A part of `hints6_6`. -/
def hints6_6_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 32)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 99)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 130) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 106)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 67)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 138)) (.leaf 0)) (.fork (.leaf 2) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 64)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_6`. -/
def hints6_6_20 : Bank ℕ :=
  .fork hints6_6_18 hints6_6_19

/-- A part of `hints6_6`. -/
def hints6_6_21 : Bank ℕ :=
  .fork hints6_6_17 hints6_6_20

/-- A part of `hints6_6`. -/
def hints6_6_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 121)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 150)) (.leaf 0)) (.fork (.leaf 9)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 16) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 12) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 27) (.leaf 0))) (.fork (.fork (.leaf 77)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 44)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 112))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 61)) (.fork (.leaf 0) (.leaf 109))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 47)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_6`. -/
def hints6_6_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 104) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 54) (.leaf 97))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 94))) (.fork (.fork (.leaf 128) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 59)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 1) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 62)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_6`. -/
def hints6_6_24 : Bank ℕ :=
  .fork hints6_6_22 hints6_6_23

/-- A part of `hints6_6`. -/
def hints6_6_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 87))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 19) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 84))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 22)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 122)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 71)) (.fork (.leaf 0)
      (.leaf 119))))))

/-- A part of `hints6_6`. -/
def hints6_6_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 34)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 37)) (.fork (.leaf 133) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 143)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 69)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 140)) (.leaf 0)) (.fork (.leaf 4) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 111)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 6) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 72)) (.fork
      (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_6`. -/
def hints6_6_27 : Bank ℕ :=
  .fork hints6_6_25 hints6_6_26

/-- A part of `hints6_6`. -/
def hints6_6_28 : Bank ℕ :=
  .fork hints6_6_24 hints6_6_27

/-- A part of `hints6_6`. -/
def hints6_6_29 : Bank ℕ :=
  .fork hints6_6_21 hints6_6_28

/-- A part of `hints6_6`. -/
def hints6_6_30 : Bank ℕ :=
  .fork hints6_6_14 hints6_6_29

/-- The far neighbours of the far points of the chart 6_6. -/
def slots6_6 : Slots :=
  ⟨(.fork (.fork (.fork (.leaf 2) (.leaf 1)) (.leaf 1)) (.fork (.fork (.leaf 1) (.leaf 2))
      (.leaf 1))),
    (.fork (.fork (.fork (.leaf 3) (.leaf 1)) (.leaf 5)) (.fork (.fork (.leaf 4) (.leaf 0))
        (.leaf 0))),
    (.fork (.fork (.fork (.leaf 5) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 2))
        (.leaf 0)))⟩

/-- The first names of the outside neighbours of the far points of the board 6_6. -/
def offsets6_6 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 12) (.leaf 27)) (.leaf 19)) (.fork (.fork (.leaf 15) (.leaf 31))
      (.leaf 23)))

/-- The names of the board 6_6. -/
def index6_6 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 5 1))) (.leaf
      (.outside 1 1))) (.fork (.leaf (.far 2)) (.leaf (.outside 3 1)))) (.fork (.fork (.leaf
      (.near 3)) (.leaf (.outside 2 1))) (.fork (.leaf (.outside 0 0)) (.leaf (.outside 4 1)))))
      (.fork (.fork (.fork (.leaf (.near 1)) (.leaf (.outside 1 3))) (.fork (.leaf (.far 4)) (.leaf
      (.outside 3 3)))) (.fork (.fork (.leaf (.far 0)) (.leaf (.outside 2 3))) (.fork (.leaf
      (.outside 0 2)) (.leaf (.outside 4 3)))))) (.fork (.fork (.fork (.fork (.fork (.leaf
      (.near 0)) (.leaf (.outside 5 2))) (.leaf (.outside 1 2))) (.fork (.leaf (.far 3)) (.leaf
      (.outside 3 2)))) (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 2 2))) (.fork (.leaf
      (.outside 0 1)) (.leaf (.outside 4 2))))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf
      (.outside 2 0))) (.fork (.leaf (.far 5)) (.leaf (.outside 4 0)))) (.fork (.fork (.leaf
      (.far 1)) (.leaf (.outside 3 0))) (.fork (.leaf (.outside 1 0)) (.leaf (.outside 5 0))))))),
    (· + 1), (· + 6), fun i j => offsets6_6.read i + j⟩

/-- The pentagons of the cells of the board 6_6. -/
def hints6_6 : Bank ℕ :=
  hints6_6_30

/-- The board 6_6 has no model. -/
theorem refuted6_6 {X : Type} {R : C.Rep X} (M : board6_6.Model C R) : False :=
  false_of_good (last := 6368)
    ((((good_zero M db6_6 14).extendTo part6_6_0 (n := 4000) rfl).extendTo part6_6_1
        (n := 5650) rfl).extendTo part6_6_2 (n := 6369) rfl)
    (by decide +kernel)

/-- The chart 6_6 is impossible. -/
theorem absent6_6 {X : Type} [Fintype X] {R : C.Rep X} (hfive : Five R) {x : X}
    (chart : Chart R x 6 (graphs6.read 6)) : False := by
  obtain ⟨F⟩ := makeFrame hfive chart slots6_6 (by decide +kernel)
  exact refuted6_6 (F.model index6_6 hints6_6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel))

end RACatalog.S4N0.RA2963
