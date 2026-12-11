/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_673.Part0

/-!
# The board 10_673 of $2997_{3013}$ has no model

The board of the chart 673 of the far graphs on 10 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 10_673. -/
def offsets10_673 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.leaf 16) (.leaf 36)) (.leaf 28)) (.fork (.leaf 22) (.leaf 32)))
      (.fork (.fork (.fork (.leaf 19) (.leaf 38)) (.leaf 30)) (.fork (.leaf 25) (.leaf 34))))

/-- The names of the board 10_673. -/
def index10_673 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 6 0))) (.leaf
      (.outside 0 0))) (.fork (.leaf (.far 2)) (.leaf (.outside 2 2)))) (.fork (.fork (.fork (.leaf
      (.near 3)) (.leaf (.outside 8 0))) (.leaf (.outside 1 1))) (.fork (.leaf (.far 6)) (.leaf
      (.outside 4 0))))) (.fork (.fork (.fork (.fork (.leaf (.near 1)) (.leaf (.outside 7 0)))
      (.leaf (.outside 0 2))) (.fork (.leaf (.far 4)) (.leaf (.outside 3 1)))) (.fork (.fork (.fork
      (.leaf (.far 0)) (.leaf (.outside 9 0))) (.leaf (.outside 2 0))) (.fork (.leaf (.far 8))
      (.leaf (.outside 5 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf (.near 0)) (.leaf
      (.outside 6 1))) (.leaf (.outside 0 1))) (.fork (.leaf (.far 3)) (.leaf (.outside 3 0))))
      (.fork (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 8 1))) (.leaf (.outside 1 2))) (.fork
      (.leaf (.far 7)) (.leaf (.outside 4 1))))) (.fork (.fork (.fork (.fork (.leaf (.near 2))
      (.leaf (.outside 7 1))) (.leaf (.outside 1 0))) (.fork (.leaf (.far 5)) (.leaf
      (.outside 3 2)))) (.fork (.fork (.fork (.leaf (.far 1)) (.leaf (.outside 9 1))) (.leaf
      (.outside 2 1))) (.fork (.leaf (.far 9)) (.leaf (.outside 5 1))))))),
    (· + 1), (· + 6), fun i j => offsets10_673.read i + j⟩

/-- The board 10_673 has no model. -/
theorem refuted10_673 {X : Type} {R : C.Rep X} (M : board10_673.Model C R) : False :=
  false_of_good (last := 1503)
    ((good_zero M db10_673 14).extendTo part10_673_0 (n := 1504) rfl)
    (by decide +kernel)

/-- The chart 10_673 is impossible. -/
theorem absent10_673 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 10 0x1c01a0540c00c000000000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted10_673 (F.model index10_673 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
