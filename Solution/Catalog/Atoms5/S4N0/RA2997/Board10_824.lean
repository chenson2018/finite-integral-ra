/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_824.Part0

/-!
# The board 10_824 of $2997_{3013}$ has no model

The board of the chart 824 of the far graphs on 10 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 10_824. -/
def offsets10_824 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.leaf 16) (.leaf 36)) (.leaf 26)) (.fork (.leaf 21) (.leaf 31)))
      (.fork (.fork (.fork (.leaf 18) (.leaf 38)) (.leaf 29)) (.fork (.leaf 23) (.leaf 34))))

/-- The names of the board 10_824. -/
def index10_824 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 6 1))) (.leaf
      (.outside 0 0))) (.fork (.leaf (.far 2)) (.leaf (.outside 3 1)))) (.fork (.fork (.fork (.leaf
      (.near 3)) (.leaf (.outside 8 0))) (.leaf (.outside 1 2))) (.fork (.leaf (.far 6)) (.leaf
      (.outside 4 2))))) (.fork (.fork (.fork (.fork (.leaf (.near 1)) (.leaf (.outside 7 0)))
      (.leaf (.outside 1 0))) (.fork (.leaf (.far 4)) (.leaf (.outside 4 0)))) (.fork (.fork (.fork
      (.leaf (.far 0)) (.leaf (.outside 9 0))) (.leaf (.outside 2 1))) (.fork (.leaf (.far 8))
      (.leaf (.outside 5 1)))))) (.fork (.fork (.fork (.fork (.fork (.leaf (.near 0)) (.leaf
      (.outside 6 2))) (.leaf (.outside 0 1))) (.fork (.leaf (.far 3)) (.leaf (.outside 3 2))))
      (.fork (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 8 1))) (.leaf (.outside 2 0))) (.fork
      (.leaf (.far 7)) (.leaf (.outside 5 0))))) (.fork (.fork (.fork (.fork (.leaf (.near 2))
      (.leaf (.outside 7 1))) (.leaf (.outside 1 1))) (.fork (.leaf (.far 5)) (.leaf
      (.outside 4 1)))) (.fork (.fork (.fork (.leaf (.far 1)) (.leaf (.outside 9 1))) (.leaf
      (.outside 3 0))) (.fork (.leaf (.far 9)) (.leaf (.outside 6 0))))))),
    (· + 1), (· + 6), fun i j => offsets10_824.read i + j⟩

/-- The board 10_824 has no model. -/
theorem refuted10_824 {X : Type} {R : C.Rep X} (M : board10_824.Model C R) : False :=
  false_of_good (last := 23)
    ((good_zero M db10_824 13).extendTo part10_824_0 (n := 24) rfl)
    (by decide +kernel)

/-- The chart 10_824 is impossible. -/
theorem absent10_824 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 10 0xa43403805008010000000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted10_824 (F.model index10_824 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
