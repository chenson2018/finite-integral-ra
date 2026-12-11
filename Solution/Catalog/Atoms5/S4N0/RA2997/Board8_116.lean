/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_116.Part3

/-!
# The board 8_116 of $2997_{3013}$ has no model

The board of the chart 116 of the far graphs on 8 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 8_116. -/
def offsets8_116 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 14) (.leaf 22)) (.fork (.leaf 18) (.leaf 26))) (.fork (.fork
      (.leaf 16) (.leaf 24)) (.fork (.leaf 20) (.leaf 28))))

/-- The names of the board 8_116. -/
def index8_116 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 1 0))) (.fork (.leaf (.far 2))
      (.leaf (.outside 5 0)))) (.fork (.fork (.leaf (.near 3)) (.leaf (.outside 3 0))) (.fork
      (.leaf (.far 6)) (.leaf (.outside 7 0))))) (.fork (.fork (.fork (.leaf (.near 1)) (.leaf
      (.outside 2 0))) (.fork (.leaf (.far 4)) (.leaf (.outside 6 0)))) (.fork (.fork (.leaf
      (.far 0)) (.leaf (.outside 4 0))) (.leaf (.outside 0 0))))) (.fork (.fork (.fork (.fork
      (.leaf (.near 0)) (.leaf (.outside 1 1))) (.fork (.leaf (.far 3)) (.leaf (.outside 5 1))))
      (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 3 1))) (.fork (.leaf (.far 7)) (.leaf
      (.outside 7 1))))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf (.outside 2 1))) (.fork
      (.leaf (.far 5)) (.leaf (.outside 6 1)))) (.fork (.fork (.leaf (.far 1)) (.leaf
      (.outside 4 1))) (.leaf (.outside 0 1)))))),
    (· + 1), (· + 6), fun i j => offsets8_116.read i + j⟩

/-- The board 8_116 has no model. -/
theorem refuted8_116 {X : Type} {R : C.Rep X} (M : board8_116.Model C R) : False :=
  false_of_good (last := 9036)
    (((((good_zero M db8_116 14).extendTo part8_116_0 (n := 4000) rfl).extendTo part8_116_1
        (n := 7213) rfl).extendTo part8_116_2 (n := 8304) rfl).extendTo part8_116_3 (n := 9037) rfl)
    (by decide +kernel)

/-- The chart 8_116 is impossible. -/
theorem absent8_116 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 8 0x700e01c030040000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted8_116 (F.model index8_116 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
