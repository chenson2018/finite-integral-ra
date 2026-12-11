/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_904.Part0

/-!
# The board 10_904 of $2997_{3013}$ has no model

The board of the chart 904 of the far graphs on 10 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 10_904. -/
def offsets10_904 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.leaf 16) (.leaf 34)) (.leaf 26)) (.fork (.leaf 21) (.leaf 30)))
      (.fork (.fork (.fork (.leaf 19) (.leaf 36)) (.leaf 28)) (.fork (.leaf 23) (.leaf 32))))

/-- The names of the board 10_904. -/
def index10_904 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 7 0))) (.leaf
      (.outside 0 0))) (.fork (.leaf (.far 2)) (.leaf (.outside 3 1)))) (.fork (.fork (.fork (.leaf
      (.near 3)) (.leaf (.outside 9 0))) (.leaf (.outside 1 1))) (.fork (.leaf (.far 6)) (.leaf
      (.outside 5 0))))) (.fork (.fork (.fork (.fork (.leaf (.near 1)) (.leaf (.outside 8 0)))
      (.leaf (.outside 0 2))) (.fork (.leaf (.far 4)) (.leaf (.outside 4 0)))) (.fork (.fork (.leaf
      (.far 0)) (.leaf (.outside 2 1))) (.fork (.leaf (.far 8)) (.leaf (.outside 6 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf (.near 0)) (.leaf (.outside 7 1))) (.leaf (.outside 0 1)))
      (.fork (.leaf (.far 3)) (.leaf (.outside 3 2)))) (.fork (.fork (.fork (.leaf (.near 4))
      (.leaf (.outside 9 1))) (.leaf (.outside 2 0))) (.fork (.leaf (.far 7)) (.leaf
      (.outside 5 1))))) (.fork (.fork (.fork (.fork (.leaf (.near 2)) (.leaf (.outside 8 1)))
      (.leaf (.outside 1 0))) (.fork (.leaf (.far 5)) (.leaf (.outside 4 1)))) (.fork (.fork (.leaf
      (.far 1)) (.leaf (.outside 3 0))) (.fork (.leaf (.far 9)) (.leaf (.outside 6 1))))))),
    (· + 1), (· + 6), fun i j => offsets10_904.read i + j⟩

/-- The board 10_904 has no model. -/
theorem refuted10_904 {X : Type} {R : C.Rep X} (M : board10_904.Model C R) : False :=
  false_of_good (last := 22)
    ((good_zero M db10_904 13).extendTo part10_904_0 (n := 23) rfl)
    (by decide +kernel)

/-- The chart 10_904 is impossible. -/
theorem absent10_904 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 10 0x1c01c01c0a018010000000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted10_904 (F.model index10_904 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
