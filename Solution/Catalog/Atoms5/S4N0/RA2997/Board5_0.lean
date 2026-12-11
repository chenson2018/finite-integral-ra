/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board5_0.Part0

/-!
# The board 5_0 of $2997_{3013}$ has no model

The board of the chart 0 of the far graphs on 5 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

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

/-- The board 5_0 has no model. -/
theorem refuted5_0 {X : Type} {R : C.Rep X} (M : board5_0.Model C R) : False :=
  false_of_good (last := 23)
    ((good_zero M db5_0 12).extendTo part5_0_0 (n := 24) rfl)
    (by decide +kernel)

/-- The chart 5_0 is impossible. -/
theorem absent5_0 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 5 0x60040000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted5_0 (F.model index5_0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
