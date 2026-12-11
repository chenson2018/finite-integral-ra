/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board7_32.Part13

/-!
# The board 7_32 of $2997_{3013}$ has no model

The board of the chart 32 of the far graphs on 7 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 7_32. -/
def offsets7_32 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 13) (.leaf 23)) (.fork (.leaf 17) (.leaf 28))) (.fork (.fork
      (.leaf 15) (.leaf 26)) (.leaf 20)))

/-- The names of the board 7_32. -/
def index7_32 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 1 1))) (.fork (.leaf (.far 2))
      (.leaf (.outside 4 1)))) (.fork (.fork (.leaf (.near 3)) (.leaf (.outside 3 0))) (.fork
      (.leaf (.far 6)) (.leaf (.outside 6 0))))) (.fork (.fork (.fork (.leaf (.near 1)) (.leaf
      (.outside 2 1))) (.fork (.leaf (.far 4)) (.leaf (.outside 5 0)))) (.fork (.fork (.leaf
      (.far 0)) (.leaf (.outside 3 2))) (.leaf (.outside 0 1))))) (.fork (.fork (.fork (.fork
      (.leaf (.near 0)) (.leaf (.outside 2 0))) (.fork (.leaf (.far 3)) (.leaf (.outside 4 2))))
      (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 3 1))) (.fork (.leaf (.outside 0 0)) (.leaf
      (.outside 6 1))))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf (.outside 2 2))) (.fork
      (.leaf (.far 5)) (.leaf (.outside 5 1)))) (.fork (.fork (.leaf (.far 1)) (.leaf
      (.outside 4 0))) (.leaf (.outside 1 0)))))),
    (· + 1), (· + 6), fun i j => offsets7_32.read i + j⟩

/-- The board 7_32 has no model. -/
theorem refuted7_32 {X : Type} {R : C.Rep X} (M : board7_32.Model C R) : False :=
  false_of_good (last := 17017)
    (((((((((((((((good_zero M db7_32 14).extendTo part7_32_0 (n := 4000) rfl).extendTo part7_32_1
        (n := 7183) rfl).extendTo part7_32_2 (n := 8509) rfl).extendTo part7_32_3
        (n := 9417) rfl).extendTo part7_32_4 (n := 10203) rfl).extendTo part7_32_5
        (n := 11010) rfl).extendTo part7_32_6 (n := 11821) rfl).extendTo part7_32_7
        (n := 12850) rfl).extendTo part7_32_8 (n := 13581) rfl).extendTo part7_32_9
        (n := 14319) rfl).extendTo part7_32_10 (n := 15024) rfl).extendTo part7_32_11
        (n := 15959) rfl).extendTo part7_32_12 (n := 16721) rfl).extendTo part7_32_13
        (n := 17018) rfl)
    (by decide +kernel)

/-- The chart 7_32 is impossible. -/
theorem absent7_32 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 7 0x7038030040000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted7_32 (F.model index7_32 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
