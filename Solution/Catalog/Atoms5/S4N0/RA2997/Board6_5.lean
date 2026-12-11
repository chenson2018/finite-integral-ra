/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_5.Part0

/-!
# The board 6_5 of $2997_{3013}$ has no model

The board 6_5 has no model, and the chart are impossible: the chart gives a shared frame
    (`frames`), which gives a model of the board (`rawModel`).
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The pairs of far points of the chart 6_5 with a shared outside neighbour. -/
abbrev pairs6_5 : Pairs 6 12 :=
  ⟨![0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 4], ![1, 2, 4, 5, 2, 3, 5, 3, 4, 4, 5, 5]⟩

/-- The names of the frame of the names of the board 6_5. -/
def tags6_5 : Fin 24 → Name 6 12 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .joint 0, .joint 1, .joint 2, .joint 3, .joint 4, .joint 5, .joint 6, .joint 7,
      .joint 8, .joint 9, .joint 10, .joint 11]

/-- The names of the board 6_5. -/
def index6_5 : SharedIndex 6 12 pairs6_5 0x10020040000000 board6_5 where
  tag := tags6_5
  valid := by
    change ∀ z : Fin 24, live pairs6_5 0x10020040000000 (tags6_5 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags6_5 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags6_5 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags6_5 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 12, ∃ z, tags6_5 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount pairs6_5 0x10020040000000 i),
        ∃ z, tags6_5 z = .privatePt i j) i ⟨j, h⟩

/-- The board 6_5 has no model. -/
theorem refuted6_5 {X : Type} {R : C.Rep X} (M : board6_5.Model C R) : False :=
  false_of_good (last := 1393)
    ((good_zero M db6_5 13).extendTo part6_5_0 (n := 1394) rfl)
    (by decide +kernel)

/-- The chart 6_5 is impossible. -/
theorem absent6_5 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 6 0x10020040000000) : False := by
  classical
  obtain ⟨h⟩ := select R x chart
  obtain ⟨s⟩ := selectShared h pairs6_5 (by decide +kernel)
  obtain ⟨_, ⟨F⟩⟩ := frames h s
  exact refuted6_5 (rawModel index6_5 F (by decide +kernel) (by decide +kernel))

end RACatalog.S4N0.RA2997
