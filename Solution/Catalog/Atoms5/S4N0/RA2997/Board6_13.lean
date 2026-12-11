/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_13.Part2

/-!
# The board 6_13 of $2997_{3013}$ has no model

The board of the chart 13 of the far graphs on 6 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 6_13. -/
def offsets6_13 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 12) (.leaf 24)) (.leaf 18)) (.fork (.fork (.leaf 15) (.leaf 26))
      (.leaf 21)))

/-- The names of the board 6_13. -/
def index6_13 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 1 1))) (.fork (.leaf (.far 2))
      (.leaf (.outside 4 0)))) (.fork (.fork (.leaf (.near 3)) (.leaf (.outside 2 2))) (.leaf
      (.outside 0 0)))) (.fork (.fork (.fork (.leaf (.near 1)) (.leaf (.outside 2 0))) (.fork
      (.leaf (.far 4)) (.leaf (.outside 5 0)))) (.fork (.fork (.leaf (.far 0)) (.leaf
      (.outside 3 1))) (.leaf (.outside 0 2))))) (.fork (.fork (.fork (.fork (.leaf (.near 0))
      (.leaf (.outside 1 2))) (.fork (.leaf (.far 3)) (.leaf (.outside 4 1)))) (.fork (.fork (.leaf
      (.near 4)) (.leaf (.outside 3 0))) (.leaf (.outside 0 1)))) (.fork (.fork (.fork (.leaf
      (.near 2)) (.leaf (.outside 2 1))) (.fork (.leaf (.far 5)) (.leaf (.outside 5 1)))) (.fork
      (.fork (.leaf (.far 1)) (.leaf (.outside 3 2))) (.leaf (.outside 1 0)))))),
    (· + 1), (· + 6), fun i j => offsets6_13.read i + j⟩

/-- The board 6_13 has no model. -/
theorem refuted6_13 {X : Type} {R : C.Rep X} (M : board6_13.Model C R) : False :=
  false_of_good (last := 6044)
    ((((good_zero M db6_13 13).extendTo part6_13_0 (n := 3393) rfl).extendTo part6_13_1
        (n := 4948) rfl).extendTo part6_13_2 (n := 6045) rfl)
    (by decide +kernel)

/-- The chart 6_13 is impossible. -/
theorem absent6_13 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 6 0x38070040000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted6_13 (F.model index6_13 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
