/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_17.Part0

/-!
# The board 8_17 of $2997_{3013}$ has no model

The board of the chart 17 of the far graphs on 8 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 8_17. -/
def offsets8_17 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 14) (.leaf 27)) (.fork (.leaf 20) (.leaf 34))) (.fork (.fork
      (.leaf 17) (.leaf 31)) (.fork (.leaf 23) (.leaf 36))))

/-- The names of the board 8_17. -/
def index8_17 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 5 1))) (.leaf
      (.outside 0 2))) (.fork (.leaf (.far 2)) (.leaf (.outside 3 1)))) (.fork (.fork (.fork (.leaf
      (.near 3)) (.leaf (.outside 7 0))) (.leaf (.outside 2 0))) (.fork (.leaf (.far 6)) (.leaf
      (.outside 4 1))))) (.fork (.fork (.fork (.fork (.leaf (.near 1)) (.leaf (.outside 6 0)))
      (.leaf (.outside 1 1))) (.fork (.leaf (.far 4)) (.leaf (.outside 3 3)))) (.fork (.fork (.leaf
      (.far 0)) (.leaf (.outside 2 2))) (.fork (.leaf (.outside 0 0)) (.leaf (.outside 4 3))))))
      (.fork (.fork (.fork (.fork (.fork (.leaf (.near 0)) (.leaf (.outside 5 2))) (.leaf
      (.outside 1 0))) (.fork (.leaf (.far 3)) (.leaf (.outside 3 2)))) (.fork (.fork (.fork (.leaf
      (.near 4)) (.leaf (.outside 7 1))) (.leaf (.outside 2 1))) (.fork (.leaf (.far 7)) (.leaf
      (.outside 4 2))))) (.fork (.fork (.fork (.fork (.leaf (.near 2)) (.leaf (.outside 6 1)))
      (.leaf (.outside 1 2))) (.fork (.leaf (.far 5)) (.leaf (.outside 4 0)))) (.fork (.fork (.leaf
      (.far 1)) (.leaf (.outside 3 0))) (.fork (.leaf (.outside 0 1)) (.leaf (.outside 5 0))))))),
    (· + 1), (· + 6), fun i j => offsets8_17.read i + j⟩

/-- The board 8_17 has no model. -/
theorem refuted8_17 {X : Type} {R : C.Rep X} (M : board8_17.Model C R) : False :=
  false_of_good (last := 39)
    ((good_zero M db8_17 13).extendTo part8_17_0 (n := 40) rfl)
    (by decide +kernel)

/-- The chart 8_17 is impossible. -/
theorem absent8_17 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 8 0x580d00c000000000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted8_17 (F.model index8_17 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
