/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2963.Board5_5.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2963.Census

/-!
# The board 5_5 of $2963_{3013}$ has no model

The board of the chart 5 of the far graphs on 5 vertices has no model, and the chart is
impossible: it gives a frame (`Bounded2963.makeFrame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded Bounded2963

/-- A part of `hints5_5`. -/
def hints5_5_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 74)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 16)) (.fork
      (.leaf 0) (.leaf 61)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 42))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 98)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 78) (.leaf 50))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 119)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 91)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 109) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 107)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 95)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 117)) (.leaf 0)) (.fork (.leaf 28)
      (.leaf 72))))))

/-- A part of `hints5_5`. -/
def hints5_5_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 19)) (.fork
      (.leaf 0) (.leaf 62)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 35)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 43))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 27) (.leaf 71)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 85) (.leaf 64)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 88)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 4) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 81) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 40)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints5_5`. -/
def hints5_5_2 : Bank ℕ :=
  .fork hints5_5_0 hints5_5_1

/-- A part of `hints5_5`. -/
def hints5_5_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 96)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 76) (.leaf 124)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 33)) (.fork (.fork (.leaf 0) (.leaf 122)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 100)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 80) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 6) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 56)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 83) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 14)) (.fork (.leaf 0) (.leaf 47))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 21)) (.fork (.leaf 0) (.leaf 66)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 38)) (.fork (.leaf 30) (.leaf 0))))))

/-- A part of `hints5_5`. -/
def hints5_5_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 11)) (.fork
      (.leaf 52) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 69))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 59)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 45))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 93)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 37)) (.fork
      (.leaf 9) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 86))
      (.leaf 57)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 104) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 54) (.leaf 48))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 114)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 90)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 112)) (.leaf 24)) (.fork (.leaf 0) (.leaf 67)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 102) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints5_5`. -/
def hints5_5_5 : Bank ℕ :=
  .fork hints5_5_3 hints5_5_4

/-- A part of `hints5_5`. -/
def hints5_5_6 : Bank ℕ :=
  .fork hints5_5_2 hints5_5_5

/-- A part of `hints5_5`. -/
def hints5_5_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 75)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 17)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 123)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 121)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 99)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 79) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 120)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 92)) (.leaf 13)) (.fork (.leaf 0) (.leaf 46))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 110) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 2)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 29)
      (.leaf 0))))))

/-- A part of `hints5_5`. -/
def hints5_5_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 20)) (.fork
      (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 68))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 58)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 44))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 36)) (.fork
      (.leaf 8) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 31)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 103) (.leaf 65)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 53) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 113)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 89)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 111)) (.leaf 23)) (.fork (.leaf 5) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 101) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints5_5`. -/
def hints5_5_9 : Bank ℕ :=
  .fork hints5_5_7 hints5_5_8

/-- A part of `hints5_5`. -/
def hints5_5_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 97)) (.leaf 18))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 77) (.leaf 125)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 34)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 26) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 84) (.leaf 63)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 15)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 22)) (.fork (.leaf 3) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 39)) (.fork (.leaf 0) (.leaf 0))))))

/-- A part of `hints5_5`. -/
def hints5_5_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 118)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 12))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.leaf 108) (.leaf 70))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 60)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.leaf 106) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 94)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 116)) (.leaf 0)) (.fork (.leaf 10) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 87)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 41)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 105) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 55) (.leaf 49))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 115)) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 25)) (.fork (.leaf 0)
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 73))))))

/-- A part of `hints5_5`. -/
def hints5_5_12 : Bank ℕ :=
  .fork hints5_5_10 hints5_5_11

/-- A part of `hints5_5`. -/
def hints5_5_13 : Bank ℕ :=
  .fork hints5_5_9 hints5_5_12

/-- A part of `hints5_5`. -/
def hints5_5_14 : Bank ℕ :=
  .fork hints5_5_6 hints5_5_13

/-- The far neighbours of the far points of the chart 5_5. -/
def slots5_5 : Slots :=
  ⟨(.fork (.fork (.fork (.leaf 2) (.leaf 2)) (.leaf 2)) (.fork (.leaf 2) (.leaf 2))),
    (.fork (.fork (.fork (.leaf 2) (.leaf 1)) (.leaf 0)) (.fork (.leaf 3) (.leaf 0))),
    (.fork (.fork (.fork (.leaf 3) (.leaf 2)) (.leaf 4)) (.fork (.leaf 4) (.leaf 1)))⟩

/-- The first names of the outside neighbours of the far points of the board 5_5. -/
def offsets5_5 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 11) (.leaf 23)) (.leaf 17)) (.fork (.leaf 14) (.leaf 20)))

/-- The names of the board 5_5. -/
def index5_5 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 1 2))) (.fork (.leaf (.far 2))
      (.leaf (.outside 4 1)))) (.fork (.fork (.leaf (.near 3)) (.leaf (.outside 3 0))) (.leaf
      (.outside 0 1)))) (.fork (.fork (.fork (.leaf (.near 1)) (.leaf (.outside 2 1))) (.leaf
      (.far 4))) (.fork (.fork (.leaf (.far 0)) (.leaf (.outside 3 2))) (.leaf (.outside 1 0)))))
      (.fork (.fork (.fork (.fork (.leaf (.near 0)) (.leaf (.outside 2 0))) (.fork (.leaf (.far 3))
      (.leaf (.outside 4 2)))) (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 3 1))) (.leaf
      (.outside 0 2)))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf (.outside 2 2))) (.leaf
      (.outside 0 0))) (.fork (.fork (.leaf (.far 1)) (.leaf (.outside 4 0))) (.leaf
      (.outside 1 1)))))),
    (· + 1), (· + 6), fun i j => offsets5_5.read i + j⟩

/-- The pentagons of the cells of the board 5_5. -/
def hints5_5 : Bank ℕ :=
  hints5_5_14

/-- The board 5_5 has no model. -/
theorem refuted5_5 {X : Type} {R : C.Rep X} (M : board5_5.Model C R) : False :=
  false_of_good (last := 0)
    ((good_zero M db5_5 1).extendTo part5_5_0 (n := 1) rfl)
    (by decide +kernel)

/-- The chart 5_5 is impossible. -/
theorem absent5_5 {X : Type} [Fintype X] {R : C.Rep X} (hfive : Five R) {x : X}
    (chart : Chart R x 5 (graphs5.read 5)) : False := by
  obtain ⟨F⟩ := makeFrame hfive chart slots5_5 (by decide +kernel)
  exact refuted5_5 (F.model index5_5 hints5_5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel))

end RACatalog.S4N0.RA2963
