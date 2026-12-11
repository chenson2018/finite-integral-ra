/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_58.Part0

/-!
# The board 8_58 of $2997_{3013}$ has no model

The board 8_58 has no model, and the chart are impossible: the chart gives a shared frame
    (`frames`), which gives a model of the board (`rawModel`).
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The pairs of far points of the chart 8_58 with a shared outside neighbour. -/
abbrev pairs8_58 : Pairs 8 7 :=
  ⟨![1, 1, 2, 2, 3, 3, 4], ![3, 4, 3, 4, 4, 6, 5]⟩

/-- The names of the frame of the names of the board 8_58. -/
def tags8_58 : Fin 29 → Name 8 7 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .far 6, .far 7, .joint 0, .joint 1, .joint 2, .joint 3, .joint 4, .joint 5, .joint 6,
      .privatePt 0 0, .privatePt 0 1, .privatePt 1 0, .privatePt 2 0, .privatePt 5 0,
      .privatePt 6 0, .privatePt 7 0, .privatePt 7 1]

/-- The names of the board 8_58. -/
def index8_58 : SharedIndex 8 7 pairs8_58 0xa407018010000000000 board8_58 where
  tag := tags8_58
  valid := by
    change ∀ z : Fin 29, live pairs8_58 0xa407018010000000000 (tags8_58 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags8_58 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags8_58 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 8, ∃ z, tags8_58 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 7, ∃ z, tags8_58 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 8, ∀ j : Fin
          (privateCount pairs8_58 0xa407018010000000000 i),
        ∃ z, tags8_58 z = .privatePt i j) i ⟨j, h⟩

/-- The board 8_58 has no model. -/
theorem refuted8_58 {X : Type} {R : C.Rep X} (M : board8_58.Model C R) : False :=
  false_of_good (last := 681)
    ((good_zero M db8_58 13).extendTo part8_58_0 (n := 682) rfl)
    (by decide +kernel)

/-- The chart 8_58 is impossible. -/
theorem absent8_58 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 8 0xa407018010000000000) : False := by
  classical
  obtain ⟨h⟩ := select R x chart
  obtain ⟨s⟩ := selectShared h pairs8_58 (by decide +kernel)
  obtain ⟨_, ⟨F⟩⟩ := frames h s
  exact refuted8_58 (rawModel index8_58 F (by decide +kernel) (by decide +kernel))

end RACatalog.S4N0.RA2997
