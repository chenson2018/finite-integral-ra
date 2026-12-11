/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_4.Part0

/-!
# The board 6_4 of $2997_{3013}$ has no model

The board of the chart 4 of the far graphs on 6 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 6_4. -/
def offsets6_4 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 12) (.leaf 26)) (.leaf 18)) (.fork (.fork (.leaf 15) (.leaf 28))
      (.leaf 22)))

/-- The names of the board 6_4. -/
def index6_4 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 1 1))) (.fork (.leaf (.far 2))
      (.leaf (.outside 3 2)))) (.fork (.fork (.leaf (.near 3)) (.leaf (.outside 2 2))) (.fork
      (.leaf (.outside 0 0)) (.leaf (.outside 5 0))))) (.fork (.fork (.fork (.leaf (.near 1))
      (.leaf (.outside 2 0))) (.fork (.leaf (.far 4)) (.leaf (.outside 4 0)))) (.fork (.fork (.leaf
      (.far 0)) (.leaf (.outside 3 0))) (.leaf (.outside 0 2))))) (.fork (.fork (.fork (.fork
      (.leaf (.near 0)) (.leaf (.outside 1 2))) (.fork (.leaf (.far 3)) (.leaf (.outside 3 3))))
      (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 2 3))) (.fork (.leaf (.outside 0 1)) (.leaf
      (.outside 5 1))))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf (.outside 2 1))) (.fork
      (.leaf (.far 5)) (.leaf (.outside 4 1)))) (.fork (.fork (.leaf (.far 1)) (.leaf
      (.outside 3 1))) (.leaf (.outside 1 0)))))),
    (· + 1), (· + 6), fun i j => offsets6_4.read i + j⟩

/-- The board 6_4 has no model. -/
theorem refuted6_4 {X : Type} {R : C.Rep X} (M : board6_4.Model C R) : False :=
  false_of_good (last := 14)
    ((good_zero M db6_4 12).extendTo part6_4_0 (n := 15) rfl)
    (by decide +kernel)

/-- The chart 6_4 is impossible. -/
theorem absent6_4 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 6 0x2c070000000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted6_4 (F.model index6_4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
