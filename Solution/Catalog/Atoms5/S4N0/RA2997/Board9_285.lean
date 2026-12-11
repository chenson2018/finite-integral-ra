/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board9_285.Part2

/-!
# The board 9_285 of $2997_{3013}$ has no model

The board of the chart 285 of the far graphs on 9 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 9_285. -/
def offsets9_285 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.leaf 15) (.leaf 32)) (.leaf 23)) (.fork (.leaf 19) (.leaf 28)))
      (.fork (.fork (.leaf 17) (.leaf 26)) (.fork (.leaf 21) (.leaf 30))))

/-- The names of the board 9_285. -/
def index9_285 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 8 0))) (.leaf
      (.outside 0 1))) (.fork (.leaf (.far 2)) (.leaf (.outside 4 1)))) (.fork (.fork (.leaf
      (.near 3)) (.leaf (.outside 2 1))) (.fork (.leaf (.far 6)) (.leaf (.outside 6 0))))) (.fork
      (.fork (.fork (.leaf (.near 1)) (.leaf (.outside 1 1))) (.fork (.leaf (.far 4)) (.leaf
      (.outside 5 0)))) (.fork (.fork (.leaf (.far 0)) (.leaf (.outside 3 1))) (.fork (.leaf
      (.far 8)) (.leaf (.outside 7 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf (.near 0))
      (.leaf (.outside 8 1))) (.leaf (.outside 1 0))) (.fork (.leaf (.far 3)) (.leaf
      (.outside 4 2)))) (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 3 0))) (.fork (.leaf
      (.far 7)) (.leaf (.outside 6 1))))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf
      (.outside 2 0))) (.fork (.leaf (.far 5)) (.leaf (.outside 5 1)))) (.fork (.fork (.leaf
      (.far 1)) (.leaf (.outside 4 0))) (.fork (.leaf (.outside 0 0)) (.leaf (.outside 7 1))))))),
    (· + 1), (· + 6), fun i j => offsets9_285.read i + j⟩

/-- The board 9_285 has no model. -/
theorem refuted9_285 {X : Type} {R : C.Rep X} (M : board9_285.Model C R) : False :=
  false_of_good (last := 5419)
    ((((good_zero M db9_285 14).extendTo part9_285_0 (n := 4274) rfl).extendTo part9_285_1
        (n := 5242) rfl).extendTo part9_285_2 (n := 5420) rfl)
    (by decide +kernel)

/-- The chart 9_285 is impossible. -/
theorem absent9_285 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 9 0x2a07007014020040000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted9_285 (F.model index9_285 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
