/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_113.Part26

/-!
# The board 8_113 of $2997_{3013}$ has no model

The board of the chart 113 of the far graphs on 8 vertices has no model, and the chart is
impossible: it gives a sketch frame (`Bounded2997.frame`) and the frame gives a model of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The first names of the outside neighbours of the far points of the board 8_113. -/
def offsets8_113 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 14) (.leaf 23)) (.fork (.leaf 19) (.leaf 28))) (.fork (.fork
      (.leaf 17) (.leaf 26)) (.fork (.leaf 21) (.leaf 30))))

/-- The names of the board 8_113. -/
def index8_113 : Index :=
  ⟨(.fork (.fork (.fork (.fork (.fork (.leaf .root) (.leaf (.outside 0 2))) (.fork (.leaf (.far 2))
      (.leaf (.outside 4 1)))) (.fork (.fork (.leaf (.near 3)) (.leaf (.outside 2 1))) (.fork
      (.leaf (.far 6)) (.leaf (.outside 6 0))))) (.fork (.fork (.fork (.leaf (.near 1)) (.leaf
      (.outside 1 1))) (.fork (.leaf (.far 4)) (.leaf (.outside 5 0)))) (.fork (.fork (.leaf
      (.far 0)) (.leaf (.outside 3 1))) (.fork (.leaf (.outside 0 0)) (.leaf (.outside 7 0))))))
      (.fork (.fork (.fork (.fork (.leaf (.near 0)) (.leaf (.outside 1 0))) (.fork (.leaf (.far 3))
      (.leaf (.outside 4 2)))) (.fork (.fork (.leaf (.near 4)) (.leaf (.outside 3 0))) (.fork
      (.leaf (.far 7)) (.leaf (.outside 6 1))))) (.fork (.fork (.fork (.leaf (.near 2)) (.leaf
      (.outside 2 0))) (.fork (.leaf (.far 5)) (.leaf (.outside 5 1)))) (.fork (.fork (.leaf
      (.far 1)) (.leaf (.outside 4 0))) (.fork (.leaf (.outside 0 1)) (.leaf (.outside 7 1))))))),
    (· + 1), (· + 6), fun i j => offsets8_113.read i + j⟩

/-- The board 8_113 has no model. -/
theorem refuted8_113 {X : Type} {R : C.Rep X} (M : board8_113.Model C R) : False :=
  false_of_good (last := 28671)
    ((((((((((((((((((((((((((((good_zero M db8_113 14).extendTo part8_113_0
        (n := 4000) rfl).extendTo part8_113_1 (n := 7582) rfl).extendTo part8_113_2
        (n := 8941) rfl).extendTo part8_113_3 (n := 9836) rfl).extendTo part8_113_4
        (n := 10761) rfl).extendTo part8_113_5 (n := 11835) rfl).extendTo part8_113_6
        (n := 13029) rfl).extendTo part8_113_7 (n := 13957) rfl).extendTo part8_113_8
        (n := 14714) rfl).extendTo part8_113_9 (n := 15510) rfl).extendTo part8_113_10
        (n := 16198) rfl).extendTo part8_113_11 (n := 16951) rfl).extendTo part8_113_12
        (n := 17732) rfl).extendTo part8_113_13 (n := 18530) rfl).extendTo part8_113_14
        (n := 19355) rfl).extendTo part8_113_15 (n := 20424) rfl).extendTo part8_113_16
        (n := 21319) rfl).extendTo part8_113_17 (n := 22176) rfl).extendTo part8_113_18
        (n := 23169) rfl).extendTo part8_113_19 (n := 24066) rfl).extendTo part8_113_20
        (n := 24741) rfl).extendTo part8_113_21 (n := 25477) rfl).extendTo part8_113_22
        (n := 26207) rfl).extendTo part8_113_23 (n := 26866) rfl).extendTo part8_113_24
        (n := 27590) rfl).extendTo part8_113_25 (n := 28352) rfl).extendTo part8_113_26
        (n := 28672) rfl)
    (by decide +kernel)

/-- The chart 8_113 is impossible. -/
theorem absent8_113 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 8 0x381c01c020040000000) : False := by
  classical
  obtain ⟨s⟩ := select R x chart
  obtain ⟨F⟩ := frame s
  exact refuted8_113 (F.model index8_113 (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
