/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2963.Board5_0.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2963.Census

/-!
# The board 5_0 of $2963_{3013}$ has no model

The board of the chart 0 of the far graphs on 5 vertices has no model, and the chart is
impossible: it gives a frame (`Bounded2963.makeFrame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded Bounded2963

/-- A part of `hints5_0`. -/
def hints5_0_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 66)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 53) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 45)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 60)) (.fork (.leaf 0)
      (.leaf 117))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 23))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 38)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 41)) (.fork (.leaf 0) (.leaf 95))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 73)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 88))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 10) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 81)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 107) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints5_0`. -/
def hints5_0_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 56))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 98))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 119))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 20))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 35)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 13) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 91))
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 109) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 70)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 78) (.leaf 85))
      (.leaf 31)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 48)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 63))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 5) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 28) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints5_0`. -/
def hints5_0_2 : Bank ℕ :=
  .fork hints5_0_0 hints5_0_1

/-- A part of `hints5_0`. -/
def hints5_0_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 124)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 55) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 61))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 96))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 18))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 33)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 112))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 25))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 40)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 68))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 83)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 75)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 90))
      (.leaf 36))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 3)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 102) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 76) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints5_0`. -/
def hints5_0_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 93))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 114))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 46)) (.fork (.leaf 0) (.leaf 100))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 8) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 86)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 51) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 15) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 43)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 58)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 80) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 50)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 65)) (.fork (.leaf 0) (.leaf 122))) (.fork (.fork (.leaf 104) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 71)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 30) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints5_0`. -/
def hints5_0_5 : Bank ℕ :=
  .fork hints5_0_3 hints5_0_4

/-- A part of `hints5_0`. -/
def hints5_0_6 : Bank ℕ :=
  .fork hints5_0_2 hints5_0_5

/-- A part of `hints5_0`. -/
def hints5_0_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 123)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 54) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 17))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 32)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 111))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 24))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 11) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 39)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 67))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 82)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 74)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 89))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 2)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 101) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints5_0`. -/
def hints5_0_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 92))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 113))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 99))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 120))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 7) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 14) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 42)) (.fork
      (.leaf 110) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 57)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 79) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 49)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 21))) (.fork (.fork (.fork (.leaf 0) (.leaf 64))
      (.fork (.leaf 0) (.leaf 121))) (.fork (.fork (.leaf 103) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 29) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints5_0`. -/
def hints5_0_9 : Bank ℕ :=
  .fork hints5_0_7 hints5_0_8

/-- A part of `hints5_0`. -/
def hints5_0_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 125)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 97)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 118))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 19))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 6)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 34)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 12) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 108) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 69))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 77) (.leaf 84)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 47))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 62)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 4)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 27) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints5_0`. -/
def hints5_0_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 94))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 115))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 72)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 87)) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 1) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 9) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 106) (.leaf 0))
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 44)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 16))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 59)) (.fork (.leaf 0) (.leaf 116))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 22))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 105) (.leaf 0)) (.leaf 37))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 52) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints5_0`. -/
def hints5_0_12 : Bank ℕ :=
  .fork hints5_0_10 hints5_0_11

/-- A part of `hints5_0`. -/
def hints5_0_13 : Bank ℕ :=
  .fork hints5_0_9 hints5_0_12

/-- A part of `hints5_0`. -/
def hints5_0_14 : Bank ℕ :=
  .fork hints5_0_6 hints5_0_13

/-- The far neighbours of the far points of the chart 5_0. -/
def slots5_0 : Slots :=
  ⟨(.fork (.fork (.fork (.leaf 1) (.leaf 2)) (.leaf 1)) (.fork (.leaf 1) (.leaf 1))),
    (.fork (.fork (.fork (.leaf 3) (.leaf 1)) (.leaf 4)) (.fork (.leaf 4) (.leaf 0))),
    (.fork (.fork (.fork (.leaf 0) (.leaf 2)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))⟩

/-- The first names of the outside neighbours of the far points of the board 5_0. -/
def offsets5_0 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 11) (.leaf 27)) (.leaf 19)) (.fork (.leaf 15) (.leaf 23)))

/-- The names of the board 5_0. -/
def index5_0 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 1 1))) (.fork (.leaf (.far 2))
      (.leaf (.outside 3 1)))) (.fork (.fork (.leaf (.near 3)) (.leaf (.outside 2 1))) (.fork
      (.leaf (.outside 0 1)) (.leaf (.outside 4 1))))) (.fork (.fork (.fork (.leaf (.near 1))
      (.leaf (.outside 1 3))) (.fork (.leaf (.far 4)) (.leaf (.outside 3 3)))) (.fork (.fork (.leaf
      (.far 0)) (.leaf (.outside 2 3))) (.leaf (.outside 0 3))))) (.fork (.fork (.fork (.fork
      (.leaf (.near 0)) (.leaf (.outside 1 2))) (.fork (.leaf (.far 3)) (.leaf (.outside 3 2))))
      (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 2 2))) (.fork (.leaf (.outside 0 2)) (.leaf
      (.outside 4 2))))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf (.outside 2 0))) (.fork
      (.leaf (.outside 0 0)) (.leaf (.outside 4 0)))) (.fork (.fork (.leaf (.far 1)) (.leaf
      (.outside 3 0))) (.leaf (.outside 1 0)))))),
    (· + 1), (· + 6), fun i j => offsets5_0.read i + j⟩

/-- The pentagons of the cells of the board 5_0. -/
def hints5_0 : Bank ℕ :=
  hints5_0_14

/-- The board 5_0 has no model. -/
theorem refuted5_0 {X : Type} {R : C.Rep X} (M : board5_0.Model C R) : False :=
  false_of_good (last := 661)
    ((good_zero M db5_0 13).extendTo part5_0_0 (n := 662) rfl)
    (by decide +kernel)

/-- The chart 5_0 is impossible. -/
theorem absent5_0 {X : Type} [Fintype X] {R : C.Rep X} (hfive : Five R) {x : X}
    (chart : Chart R x 5 (graphs5.read 0)) : False := by
  obtain ⟨F⟩ := makeFrame hfive chart slots5_0 (by decide +kernel)
  exact refuted5_0 (F.model index5_0 hints5_0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel))

end RACatalog.S4N0.RA2963
