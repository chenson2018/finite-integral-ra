/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board7_37.Part0

/-!
# The board 7_37 of $2997_{3013}$ has no model

The board of the chart 37 of the far graphs on 7 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 7_37. -/
def offsets7_37 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 13) (.leaf 22)) (.fork (.leaf 17) (.leaf 28))) (.fork (.fork
      (.leaf 15) (.leaf 25)) (.leaf 19)))

/-- The names of the board 7_37. -/
def index7_37 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 1 1))) (.fork (.leaf (.far 2))
      (.leaf (.outside 4 2)))) (.fork (.fork (.leaf (.near 3)) (.leaf (.outside 3 1))) (.fork
      (.leaf (.far 6)) (.leaf (.outside 6 0))))) (.fork (.fork (.fork (.leaf (.near 1)) (.leaf
      (.outside 2 1))) (.fork (.leaf (.far 4)) (.leaf (.outside 5 1)))) (.fork (.fork (.leaf
      (.far 0)) (.leaf (.outside 4 0))) (.leaf (.outside 0 1))))) (.fork (.fork (.fork (.fork
      (.leaf (.near 0)) (.leaf (.outside 2 0))) (.fork (.leaf (.far 3)) (.leaf (.outside 5 0))))
      (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 3 2))) (.fork (.leaf (.outside 0 0)) (.leaf
      (.outside 6 1))))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf (.outside 3 0))) (.fork
      (.leaf (.far 5)) (.leaf (.outside 5 2)))) (.fork (.fork (.leaf (.far 1)) (.leaf
      (.outside 4 1))) (.leaf (.outside 1 0)))))),
    (· + 1), (· + 6), fun i j => offsets7_37.read i + j⟩

/-- The board 7_37 has no model. -/
theorem refuted7_37 {X : Type} {R : C.Rep X} (M : board7_37.Model C R) : False :=
  false_of_good (last := 155)
    ((good_zero M db7_37 13).extendTo part7_37_0 (n := 156) rfl)
    (by decide +kernel)

/-- The chart 7_37 is impossible. -/
theorem absent7_37 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 7 0x70180500c0000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted7_37 (F.model index7_37 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
