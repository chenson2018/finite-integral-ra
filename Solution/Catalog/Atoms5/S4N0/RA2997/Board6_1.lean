/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_1.Part0

/-!
# The board 6_1 of $2997_{3013}$ has no model

The board of the chart 1 of the far graphs on 6 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 6_1. -/
def offsets6_1 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 12) (.leaf 28)) (.leaf 20)) (.fork (.fork (.leaf 16) (.leaf 31))
      (.leaf 24)))

/-- The names of the board 6_1. -/
def index6_1 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 5 1))) (.leaf
      (.outside 1 0))) (.fork (.leaf (.far 2)) (.leaf (.outside 3 0)))) (.fork (.fork (.leaf
      (.near 3)) (.leaf (.outside 2 0))) (.fork (.leaf (.outside 0 0)) (.leaf (.outside 4 0)))))
      (.fork (.fork (.fork (.leaf (.near 1)) (.leaf (.outside 1 2))) (.fork (.leaf (.far 4)) (.leaf
      (.outside 3 2)))) (.fork (.fork (.leaf (.far 0)) (.leaf (.outside 2 2))) (.fork (.leaf
      (.outside 0 2)) (.leaf (.outside 4 2)))))) (.fork (.fork (.fork (.fork (.fork (.leaf
      (.near 0)) (.leaf (.outside 5 2))) (.leaf (.outside 1 1))) (.fork (.leaf (.far 3)) (.leaf
      (.outside 3 1)))) (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 2 1))) (.fork (.leaf
      (.outside 0 1)) (.leaf (.outside 4 1))))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf
      (.outside 1 3))) (.fork (.leaf (.far 5)) (.leaf (.outside 3 3)))) (.fork (.fork (.leaf
      (.far 1)) (.leaf (.outside 2 3))) (.fork (.leaf (.outside 0 3)) (.leaf (.outside 5 0))))))),
    (· + 1), (· + 6), fun i j => offsets6_1.read i + j⟩

/-- The board 6_1 has no model. -/
theorem refuted6_1 {X : Type} {R : C.Rep X} (M : board6_1.Model C R) : False :=
  false_of_good (last := 997)
    ((good_zero M db6_1 14).extendTo part6_1_0 (n := 998) rfl)
    (by decide +kernel)

/-- The chart 6_1 is impossible. -/
theorem absent6_1 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 6 0x30030000000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted6_1 (F.model index6_1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
