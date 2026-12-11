/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_7.Part0

/-!
# The board 6_7 of $2997_{3013}$ has no model

The board 6_7 has no model, and the chart are impossible: the chart gives a shared frame
    (`frames`), which gives a model of the board (`rawModel`).
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The pairs of far points of the chart 6_7 with a shared outside neighbour. -/
abbrev pairs6_7 : Pairs 6 5 :=
  ⟨![0, 1, 2, 2, 3], ![4, 3, 3, 4, 4]⟩

/-- The names of the frame of the names of the board 6_7. -/
def tags6_7 : Fin 27 → Name 6 5 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .joint 0, .joint 1, .joint 2, .joint 3, .joint 4, .privatePt 0 0, .privatePt 0 1,
      .privatePt 1 0, .privatePt 1 1, .privatePt 2 0, .privatePt 2 1, .privatePt 3 0,
      .privatePt 4 0, .privatePt 5 0, .privatePt 5 1]

/-- The names of the board 6_7. -/
def index6_7 : SharedIndex 6 5 pairs6_7 0x1c020040000000 board6_7 where
  tag := tags6_7
  valid := by
    change ∀ z : Fin 27, live pairs6_7 0x1c020040000000 (tags6_7 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags6_7 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags6_7 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags6_7 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 5, ∃ z, tags6_7 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount pairs6_7 0x1c020040000000 i),
        ∃ z, tags6_7 z = .privatePt i j) i ⟨j, h⟩

/-- The board 6_7 has no model. -/
theorem refuted6_7 {X : Type} {R : C.Rep X} (M : board6_7.Model C R) : False :=
  false_of_good (last := 699)
    ((good_zero M db6_7 13).extendTo part6_7_0 (n := 700) rfl)
    (by decide +kernel)

/-- The chart 6_7 is impossible. -/
theorem absent6_7 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 6 0x1c020040000000) : False := by
  classical
  obtain ⟨h⟩ := select R x chart
  obtain ⟨s⟩ := selectShared h pairs6_7 (by decide +kernel)
  obtain ⟨_, ⟨F⟩⟩ := frames h s
  exact refuted6_7 (rawModel index6_7 F (by decide +kernel) (by decide +kernel))

end RACatalog.S4N0.RA2997
