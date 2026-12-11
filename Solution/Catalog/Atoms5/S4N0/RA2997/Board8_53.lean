/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_53.Part0

/-!
# The board 8_53 of $2997_{3013}$ has no model

The board of the chart 53 of the far graphs on 8 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 8_53. -/
def offsets8_53 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 14) (.leaf 28)) (.fork (.leaf 20) (.leaf 34))) (.fork (.fork
      (.leaf 17) (.leaf 31)) (.fork (.leaf 24) (.leaf 36))))

/-- The names of the board 8_53. -/
def index8_53 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 5 1))) (.leaf
      (.outside 0 2))) (.fork (.leaf (.far 2)) (.leaf (.outside 3 0)))) (.fork (.fork (.fork (.leaf
      (.near 3)) (.leaf (.outside 7 0))) (.leaf (.outside 2 0))) (.fork (.leaf (.far 6)) (.leaf
      (.outside 4 0))))) (.fork (.fork (.fork (.fork (.leaf (.near 1)) (.leaf (.outside 6 0)))
      (.leaf (.outside 1 1))) (.fork (.leaf (.far 4)) (.leaf (.outside 3 2)))) (.fork (.fork (.leaf
      (.far 0)) (.leaf (.outside 2 2))) (.fork (.leaf (.outside 0 0)) (.leaf (.outside 4 2))))))
      (.fork (.fork (.fork (.fork (.fork (.leaf (.near 0)) (.leaf (.outside 5 2))) (.leaf
      (.outside 1 0))) (.fork (.leaf (.far 3)) (.leaf (.outside 3 1)))) (.fork (.fork (.fork (.leaf
      (.near 4)) (.leaf (.outside 7 1))) (.leaf (.outside 2 1))) (.fork (.leaf (.far 7)) (.leaf
      (.outside 4 1))))) (.fork (.fork (.fork (.fork (.leaf (.near 2)) (.leaf (.outside 6 1)))
      (.leaf (.outside 1 2))) (.fork (.leaf (.far 5)) (.leaf (.outside 3 3)))) (.fork (.fork (.leaf
      (.far 1)) (.leaf (.outside 2 3))) (.fork (.leaf (.outside 0 1)) (.leaf (.outside 5 0))))))),
    (· + 1), (· + 6), fun i j => offsets8_53.read i + j⟩

/-- The board 8_53 has no model. -/
theorem refuted8_53 {X : Type} {R : C.Rep X} (M : board8_53.Model C R) : False :=
  false_of_good (last := 23)
    ((good_zero M db8_53 13).extendTo part8_53_0 (n := 24) rfl)
    (by decide +kernel)

/-- The chart 8_53 is impossible. -/
theorem absent8_53 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 8 0x1480c00c010000000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted8_53 (F.model index8_53 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
