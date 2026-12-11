/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2963.Board6_10.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2963.Census

/-!
# The board 6_10 of $2963_{3013}$ has no model

The board of the chart 10 of the far graphs on 6 vertices has no model, and the chart is
impossible: it gives a frame (`Bounded2963.makeFrame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded Bounded2963

/-- A part of `hints6_10`. -/
def hints6_10_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 44)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 29) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 49))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 34) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 39) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 107) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 122)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 112))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 117))) (.fork (.fork (.leaf 102)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 94))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 79) (.leaf 84)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 99))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 89)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_2 : Bank ℕ :=
  .fork hints6_10_0 hints6_10_1

/-- A part of `hints6_10`. -/
def hints6_10_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 69)) (.fork (.leaf 0) (.leaf 0))))
      (.fork (.fork (.fork (.leaf 0) (.leaf 59)) (.fork (.leaf 54) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 74)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 64)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 13) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 23)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 3) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 18) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 8) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 110) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 125))))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 115))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 120))) (.fork
      (.fork (.leaf 105) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_5 : Bank ℕ :=
  .fork hints6_10_3 hints6_10_4

/-- A part of `hints6_10`. -/
def hints6_10_6 : Bank ℕ :=
  .fork hints6_10_2 hints6_10_5

/-- A part of `hints6_10`. -/
def hints6_10_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 67)) (.fork (.leaf 0) (.leaf 0))))
      (.fork (.fork (.fork (.leaf 0) (.leaf 57)) (.fork (.leaf 52) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 72)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 62)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 41)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 66)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 56)) (.fork (.leaf 51) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 46)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 71)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 61)) (.fork (.leaf 31) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 36) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 108) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 123)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 113)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 118))) (.fork (.fork (.leaf 103) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_9 : Bank ℕ :=
  .fork hints6_10_7 hints6_10_8

/-- A part of `hints6_10`. -/
def hints6_10_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 91)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 126) (.leaf 81))
      (.fork (.leaf 0) (.leaf 141))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 96))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 136))))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 131) (.leaf 86)) (.fork (.leaf 0) (.leaf 146)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 92))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 77) (.leaf 82)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 97))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 87)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 15) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 25)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 5) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 20) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 10) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 129)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 144))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 139)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 134) (.leaf 0)) (.fork (.leaf 0) (.leaf 149))))))

/-- A part of `hints6_10`. -/
def hints6_10_12 : Bank ℕ :=
  .fork hints6_10_10 hints6_10_11

/-- A part of `hints6_10`. -/
def hints6_10_13 : Bank ℕ :=
  .fork hints6_10_9 hints6_10_12

/-- A part of `hints6_10`. -/
def hints6_10_14 : Bank ℕ :=
  .fork hints6_10_6 hints6_10_13

/-- A part of `hints6_10`. -/
def hints6_10_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 45)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 30) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 50))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 35) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 40) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 11) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 21)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 1) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 16) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 6) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 95))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 80) (.leaf 85)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 100))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 90)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_17 : Bank ℕ :=
  .fork hints6_10_15 hints6_10_16

/-- A part of `hints6_10`. -/
def hints6_10_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 70)) (.fork (.leaf 0) (.leaf 0))))
      (.fork (.fork (.fork (.leaf 0) (.leaf 60)) (.fork (.leaf 55) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 75)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 65)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 14) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 24)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 4) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 19) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 9) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 128)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 143))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 138)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 133) (.leaf 0)) (.fork (.leaf 0) (.leaf 148))))))

/-- A part of `hints6_10`. -/
def hints6_10_20 : Bank ℕ :=
  .fork hints6_10_18 hints6_10_19

/-- A part of `hints6_10`. -/
def hints6_10_21 : Bank ℕ :=
  .fork hints6_10_17 hints6_10_20

/-- A part of `hints6_10`. -/
def hints6_10_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 68)) (.fork (.leaf 0) (.leaf 0))))
      (.fork (.fork (.fork (.leaf 0) (.leaf 58)) (.fork (.leaf 53) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 73)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 63)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 42)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 12) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 27) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 22) (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 47)) (.fork (.leaf 2)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 17) (.leaf 0)))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 32) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 37) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 109) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 124)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 114)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 119))) (.fork (.fork (.leaf 104) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_24 : Bank ℕ :=
  .fork hints6_10_22 hints6_10_23

/-- A part of `hints6_10`. -/
def hints6_10_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 106) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 121)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 111))) (.fork (.fork (.leaf 127) (.leaf 0))
      (.fork (.leaf 0) (.leaf 142))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 137))))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 116))) (.fork (.fork
      (.leaf 132) (.leaf 0)) (.fork (.leaf 0) (.leaf 147)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 93))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 78) (.leaf 83)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 98))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 88)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints6_10`. -/
def hints6_10_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 43)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 28) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 48)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 33) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 38) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 130) (.leaf 0)) (.fork (.leaf 0) (.leaf 145))))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 140)))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 135) (.leaf 0)) (.fork (.leaf 0) (.leaf 150))))))

/-- A part of `hints6_10`. -/
def hints6_10_27 : Bank ℕ :=
  .fork hints6_10_25 hints6_10_26

/-- A part of `hints6_10`. -/
def hints6_10_28 : Bank ℕ :=
  .fork hints6_10_24 hints6_10_27

/-- A part of `hints6_10`. -/
def hints6_10_29 : Bank ℕ :=
  .fork hints6_10_21 hints6_10_28

/-- A part of `hints6_10`. -/
def hints6_10_30 : Bank ℕ :=
  .fork hints6_10_14 hints6_10_29

/-- The far neighbours of the far points of the chart 6_10. -/
def slots6_10 : Slots :=
  ⟨(.fork (.fork (.fork (.leaf 2) (.leaf 2)) (.leaf 1)) (.fork (.fork (.leaf 2) (.leaf 2))
      (.leaf 1))),
    (.fork (.fork (.fork (.leaf 3) (.leaf 1)) (.leaf 4)) (.fork (.fork (.leaf 4) (.leaf 0))
        (.leaf 0))),
    (.fork (.fork (.fork (.leaf 5) (.leaf 2)) (.leaf 0)) (.fork (.fork (.leaf 5) (.leaf 1))
        (.leaf 0)))⟩

/-- The first names of the outside neighbours of the far points of the board 6_10. -/
def offsets6_10 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 12) (.leaf 26)) (.leaf 18)) (.fork (.fork (.leaf 15) (.leaf 29))
      (.leaf 22)))

/-- The names of the board 6_10. -/
def index6_10 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 1 1))) (.fork (.leaf (.far 2))
      (.leaf (.outside 3 2)))) (.fork (.fork (.leaf (.near 3)) (.leaf (.outside 2 2))) (.fork
      (.leaf (.outside 0 0)) (.leaf (.outside 4 2))))) (.fork (.fork (.fork (.leaf (.near 1))
      (.leaf (.outside 2 0))) (.fork (.leaf (.far 4)) (.leaf (.outside 4 0)))) (.fork (.fork (.leaf
      (.far 0)) (.leaf (.outside 3 0))) (.fork (.leaf (.outside 0 2)) (.leaf (.outside 5 1))))))
      (.fork (.fork (.fork (.fork (.leaf (.near 0)) (.leaf (.outside 1 2))) (.fork (.leaf (.far 3))
      (.leaf (.outside 3 3)))) (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 2 3))) (.fork
      (.leaf (.outside 0 1)) (.leaf (.outside 5 0))))) (.fork (.fork (.fork (.leaf (.near 2))
      (.leaf (.outside 2 1))) (.fork (.leaf (.far 5)) (.leaf (.outside 4 1)))) (.fork (.fork (.leaf
      (.far 1)) (.leaf (.outside 3 1))) (.fork (.leaf (.outside 1 0)) (.leaf (.outside 5 2))))))),
    (· + 1), (· + 6), fun i j => offsets6_10.read i + j⟩

/-- The pentagons of the cells of the board 6_10. -/
def hints6_10 : Bank ℕ :=
  hints6_10_30

/-- The board 6_10 has no model. -/
theorem refuted6_10 {X : Type} {R : C.Rep X} (M : board6_10.Model C R) : False :=
  false_of_good (last := 2338)
    ((good_zero M db6_10 14).extendTo part6_10_0 (n := 2339) rfl)
    (by decide +kernel)

/-- The chart 6_10 is impossible. -/
theorem absent6_10 {X : Type} [Fintype X] {R : C.Rep X} (hfive : Five R) {x : X}
    (chart : Chart R x 6 (graphs6.read 10)) : False := by
  obtain ⟨F⟩ := makeFrame hfive chart slots6_10 (by decide +kernel)
  exact refuted6_10 (F.model index6_10 hints6_10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel))

end RACatalog.S4N0.RA2963
