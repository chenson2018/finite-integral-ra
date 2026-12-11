/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board9_286.Part0

/-!
# The board 9_286 of $2997_{3013}$ has no model

The board of the chart 286 of the far graphs on 9 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 9_286. -/
def offsets9_286 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.leaf 15) (.leaf 32)) (.leaf 24)) (.fork (.leaf 20) (.leaf 28)))
      (.fork (.fork (.leaf 17) (.leaf 26)) (.fork (.leaf 22) (.leaf 30))))

/-- The names of the board 9_286. -/
def index9_286 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 8 0))) (.leaf
      (.outside 0 1))) (.fork (.leaf (.far 2)) (.leaf (.outside 4 0)))) (.fork (.fork (.leaf
      (.near 3)) (.leaf (.outside 2 0))) (.fork (.leaf (.far 6)) (.leaf (.outside 6 0))))) (.fork
      (.fork (.fork (.leaf (.near 1)) (.leaf (.outside 1 1))) (.fork (.leaf (.far 4)) (.leaf
      (.outside 5 0)))) (.fork (.fork (.leaf (.far 0)) (.leaf (.outside 3 0))) (.fork (.leaf
      (.far 8)) (.leaf (.outside 7 0)))))) (.fork (.fork (.fork (.fork (.fork (.leaf (.near 0))
      (.leaf (.outside 8 1))) (.leaf (.outside 1 0))) (.fork (.leaf (.far 3)) (.leaf
      (.outside 4 1)))) (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 2 1))) (.fork (.leaf
      (.far 7)) (.leaf (.outside 6 1))))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf
      (.outside 1 2))) (.fork (.leaf (.far 5)) (.leaf (.outside 5 1)))) (.fork (.fork (.leaf
      (.far 1)) (.leaf (.outside 3 1))) (.fork (.leaf (.outside 0 0)) (.leaf (.outside 7 1))))))),
    (· + 1), (· + 6), fun i j => offsets9_286.read i + j⟩

/-- The board 9_286 has no model. -/
theorem refuted9_286 {X : Type} {R : C.Rep X} (M : board9_286.Model C R) : False :=
  false_of_good (last := 190)
    ((good_zero M db9_286 14).extendTo part9_286_0 (n := 191) rfl)
    (by decide +kernel)

/-- The chart 9_286 is impossible. -/
theorem absent9_286 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 9 0x3807007014020040000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted9_286 (F.model index9_286 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
