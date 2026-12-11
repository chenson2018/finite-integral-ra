/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_9.Part7

/-!
# The board 6_9 of $2997_{3013}$ has no model

The board of the chart 9 of the far graphs on 6 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 6_9. -/
def offsets6_9 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 12) (.leaf 25)) (.leaf 18)) (.fork (.fork (.leaf 15) (.leaf 28))
      (.leaf 22)))

/-- The names of the board 6_9. -/
def index6_9 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 1 1))) (.fork (.leaf (.far 2))
      (.leaf (.outside 3 2)))) (.fork (.fork (.leaf (.near 3)) (.leaf (.outside 2 2))) (.fork
      (.leaf (.outside 0 0)) (.leaf (.outside 5 0))))) (.fork (.fork (.fork (.leaf (.near 1))
      (.leaf (.outside 2 0))) (.fork (.leaf (.far 4)) (.leaf (.outside 4 1)))) (.fork (.fork (.leaf
      (.far 0)) (.leaf (.outside 3 0))) (.leaf (.outside 0 2))))) (.fork (.fork (.fork (.fork
      (.leaf (.near 0)) (.leaf (.outside 1 2))) (.fork (.leaf (.far 3)) (.leaf (.outside 4 0))))
      (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 2 3))) (.fork (.leaf (.outside 0 1)) (.leaf
      (.outside 5 1))))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf (.outside 2 1))) (.fork
      (.leaf (.far 5)) (.leaf (.outside 4 2)))) (.fork (.fork (.leaf (.far 1)) (.leaf
      (.outside 3 1))) (.leaf (.outside 1 0)))))),
    (· + 1), (· + 6), fun i j => offsets6_9.read i + j⟩

/-- The board 6_9 has no model. -/
theorem refuted6_9 {X : Type} {R : C.Rep X} (M : board6_9.Model C R) : False :=
  false_of_good (last := 10990)
    (((((((((good_zero M db6_9 14).extendTo part6_9_0 (n := 4000) rfl).extendTo part6_9_1
        (n := 6153) rfl).extendTo part6_9_2 (n := 7124) rfl).extendTo part6_9_3
        (n := 8135) rfl).extendTo part6_9_4 (n := 8916) rfl).extendTo part6_9_5
        (n := 9763) rfl).extendTo part6_9_6 (n := 10566) rfl).extendTo part6_9_7 (n := 10991) rfl)
    (by decide +kernel)

/-- The chart 6_9 is impossible. -/
theorem absent6_9 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 6 0x38030040000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted6_9 (F.model index6_9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
