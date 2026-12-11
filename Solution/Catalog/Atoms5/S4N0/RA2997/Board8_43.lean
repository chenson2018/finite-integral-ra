/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_43.Part0

/-!
# The board 8_43 of $2997_{3013}$ has no model

The board 8_43 has no model, and the chart are impossible: the chart gives a shared frame
    (`frames`), which gives a model of the board (`rawModel`).
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The pairs of far points of the chart 8_43 with a shared outside neighbour. -/
abbrev pairs8_43 : Pairs 8 10 :=
  ⟨![0, 1, 1, 1, 2, 2, 3, 3, 3, 4], ![6, 3, 4, 7, 4, 5, 4, 5, 6, 6]⟩

/-- The names of the frame of the names of the board 8_43. -/
def tags8_43 : Fin 28 → Name 8 10 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .far 6, .far 7, .joint 0, .joint 1, .joint 2, .joint 3, .joint 4, .joint 5, .joint 6,
      .joint 7, .joint 8, .joint 9, .privatePt 0 0, .privatePt 2 0, .privatePt 5 0, .privatePt 7 0]

/-- The names of the board 8_43. -/
def index8_43 : SharedIndex 8 10 pairs8_43 0x340600c010000000000 board8_43 where
  tag := tags8_43
  valid := by
    change ∀ z : Fin 28, live pairs8_43 0x340600c010000000000 (tags8_43 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags8_43 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags8_43 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 8, ∃ z, tags8_43 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 10, ∃ z, tags8_43 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 8, ∀ j : Fin
          (privateCount pairs8_43 0x340600c010000000000 i),
        ∃ z, tags8_43 z = .privatePt i j) i ⟨j, h⟩

/-- The board 8_43 has no model. -/
theorem refuted8_43 {X : Type} {R : C.Rep X} (M : board8_43.Model C R) : False :=
  false_of_good (last := 357)
    ((good_zero M db8_43 13).extendTo part8_43_0 (n := 358) rfl)
    (by decide +kernel)

/-- The chart 8_43 is impossible. -/
theorem absent8_43 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 8 0x340600c010000000000) : False := by
  classical
  obtain ⟨h⟩ := select R x chart
  obtain ⟨s⟩ := selectShared h pairs8_43 (by decide +kernel)
  obtain ⟨_, ⟨F⟩⟩ := frames h s
  exact refuted8_43 (rawModel index8_43 F (by decide +kernel) (by decide +kernel))

end RACatalog.S4N0.RA2997
