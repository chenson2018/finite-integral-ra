/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2963.Board6_15.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2963.Census

/-!
# The board 6_15 of $2963_{3013}$ has no model

The board of the chart 15 of the far graphs on 6 vertices has no model, and the chart is
impossible: it gives a frame (`Bounded2963.makeFrame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded Bounded2963

/-- A part of `hints6_15`. -/
def hints6_15_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 55) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 17))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 142))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 65)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 23))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 44)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 108) (.leaf 120))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 99)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 84)
      (.leaf 113)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 2) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 81) (.leaf 112))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 8) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 96)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 132) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints6_15`. -/
def hints6_15_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 66))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 123))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 144))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 122))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 20))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 56) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 13) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 116)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 134) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 89)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 68)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 103)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 75)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 5) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 58) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 102) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 86)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints6_15`. -/
def hints6_15_2 : Bank ℕ :=
  .fork hints6_15_0 hints6_15_1

/-- A part of `hints6_15`. -/
def hints6_15_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 149)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 71))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 121))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 18))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 39)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 137))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 25))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 12) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 110) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 79) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 94)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 73)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 115)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 3) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 91)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 34) (.leaf 0))) (.fork (.fork (.leaf 127) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 10) (.leaf 0)))
      (.fork (.fork (.leaf 101) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints6_15`. -/
def hints6_15_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 118))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 139))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 61)) (.fork (.leaf 0) (.leaf 125))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 111)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 51) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 15) (.leaf 0))) (.fork (.fork
      (.leaf 106) (.leaf 117)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 49)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 70)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 105) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 63)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 22))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 147))) (.fork (.fork (.leaf 129) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 29)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 60) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 53) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints6_15`. -/
def hints6_15_5 : Bank ℕ :=
  .fork hints6_15_3 hints6_15_4

/-- A part of `hints6_15`. -/
def hints6_15_6 : Bank ℕ :=
  .fork hints6_15_2 hints6_15_5

/-- A part of `hints6_15`. -/
def hints6_15_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 148)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 38)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 136))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 24))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 11) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 45)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 47)) (.fork (.leaf 109) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 78) (.leaf 100)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 93)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 85)
      (.leaf 114)) (.leaf 41))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 27) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 33) (.leaf 0))) (.fork (.fork (.leaf 126) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 9) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 97)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints6_15`. -/
def hints6_15_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 67))
      (.fork (.leaf 0) (.leaf 138))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 124))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 145))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 57) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 6) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 14) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 48)) (.fork
      (.leaf 135) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 90)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 69)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 104) (.leaf 0))
      (.leaf 37)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 21))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 146))) (.fork (.fork (.leaf 128) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 28) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 59)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 87)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints6_15`. -/
def hints6_15_9 : Bank ℕ :=
  .fork hints6_15_7 hints6_15_8

/-- A part of `hints6_15`. -/
def hints6_15_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 150)))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 72))
      (.fork (.leaf 0) (.leaf 143))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 19))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 31)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 40)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 133) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 88))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 80) (.leaf 0)) (.leaf 36)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 95)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 74)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 42))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 4)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 92)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 35) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 77) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints6_15`. -/
def hints6_15_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 46)) (.fork (.leaf 0)
      (.leaf 119))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 140))) (.fork (.fork (.leaf 0) (.leaf 98)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 62)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 83) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 26) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 52) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 131) (.leaf 0))
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 50)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 16))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 141))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 64)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 130) (.leaf 0)) (.leaf 43))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 30) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 54) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))

/-- A part of `hints6_15`. -/
def hints6_15_12 : Bank ℕ :=
  .fork hints6_15_10 hints6_15_11

/-- A part of `hints6_15`. -/
def hints6_15_13 : Bank ℕ :=
  .fork hints6_15_9 hints6_15_12

/-- A part of `hints6_15`. -/
def hints6_15_14 : Bank ℕ :=
  .fork hints6_15_6 hints6_15_13

/-- The far neighbours of the far points of the chart 6_15. -/
def slots6_15 : Slots :=
  ⟨(.fork (.fork (.fork (.leaf 2) (.leaf 2)) (.leaf 2)) (.fork (.fork (.leaf 2) (.leaf 2))
      (.leaf 2))),
    (.fork (.fork (.fork (.leaf 3) (.leaf 0)) (.leaf 4)) (.fork (.fork (.leaf 3) (.leaf 1))
        (.leaf 0))),
    (.fork (.fork (.fork (.leaf 4) (.leaf 2)) (.leaf 5)) (.fork (.fork (.leaf 5) (.leaf 2))
        (.leaf 1)))⟩

/-- The first names of the outside neighbours of the far points of the board 6_15. -/
def offsets6_15 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 12) (.leaf 24)) (.leaf 18)) (.fork (.fork (.leaf 15) (.leaf 27))
      (.leaf 21)))

/-- The names of the board 6_15. -/
def index6_15 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 1 1))) (.fork (.leaf (.far 2))
      (.leaf (.outside 4 0)))) (.fork (.fork (.leaf (.near 3)) (.leaf (.outside 2 2))) (.fork
      (.leaf (.outside 0 0)) (.leaf (.outside 5 1))))) (.fork (.fork (.fork (.leaf (.near 1))
      (.leaf (.outside 2 0))) (.fork (.leaf (.far 4)) (.leaf (.outside 4 2)))) (.fork (.fork (.leaf
      (.far 0)) (.leaf (.outside 3 1))) (.leaf (.outside 0 2))))) (.fork (.fork (.fork (.fork
      (.leaf (.near 0)) (.leaf (.outside 1 2))) (.fork (.leaf (.far 3)) (.leaf (.outside 4 1))))
      (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 3 0))) (.fork (.leaf (.outside 0 1)) (.leaf
      (.outside 5 2))))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf (.outside 2 1))) (.fork
      (.leaf (.far 5)) (.leaf (.outside 5 0)))) (.fork (.fork (.leaf (.far 1)) (.leaf
      (.outside 3 2))) (.leaf (.outside 1 0)))))),
    (· + 1), (· + 6), fun i j => offsets6_15.read i + j⟩

/-- The pentagons of the cells of the board 6_15. -/
def hints6_15 : Bank ℕ :=
  hints6_15_14

/-- The board 6_15 has no model. -/
theorem refuted6_15 {X : Type} {R : C.Rep X} (M : board6_15.Model C R) : False :=
  false_of_good (last := 0)
    ((good_zero M db6_15 1).extendTo part6_15_0 (n := 1) rfl)
    (by decide +kernel)

/-- The chart 6_15 is impossible. -/
theorem absent6_15 {X : Type} [Fintype X] {R : C.Rep X} (hfive : Five R) {x : X}
    (chart : Chart R x 6 (graphs6.read 15)) : False := by
  obtain ⟨F⟩ := makeFrame hfive chart slots6_15 (by decide +kernel)
  exact refuted6_15 (F.model index6_15 hints6_15 (by decide +kernel)
    (by decide +kernel) (by decide +kernel))

end RACatalog.S4N0.RA2963
