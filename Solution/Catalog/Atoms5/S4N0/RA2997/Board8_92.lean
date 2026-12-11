/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_92.Part0

/-!
# The board 8_92 of $2997_{3013}$ has no model

The board 8_92 has no model, and the chart are impossible: the chart gives a shared frame
    (`frames`), which gives a model of the board (`rawModel`).
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The pairs of far points of the chart 8_92 with a shared outside neighbour. -/
abbrev pairs8_92 : Pairs 8 5 :=
  ⟨![0, 1, 1, 3, 3], ![3, 3, 5, 5, 7]⟩

/-- The names of the frame of the names of the board 8_92. -/
def tags8_92 : Fin 29 → Name 8 5 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .far 6, .far 7, .joint 0, .joint 1, .joint 2, .joint 3, .joint 4, .privatePt 0 0,
      .privatePt 1 0, .privatePt 2 0, .privatePt 2 1, .privatePt 4 0, .privatePt 4 1,
      .privatePt 5 0, .privatePt 6 0, .privatePt 6 1, .privatePt 7 0]

/-- The names of the board 8_92. -/
def index8_92 : SharedIndex 8 5 pairs8_92 0x1c1c014030000000000 board8_92 where
  tag := tags8_92
  valid := by
    change ∀ z : Fin 29, live pairs8_92 0x1c1c014030000000000 (tags8_92 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags8_92 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags8_92 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 8, ∃ z, tags8_92 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 5, ∃ z, tags8_92 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 8, ∀ j : Fin
          (privateCount pairs8_92 0x1c1c014030000000000 i),
        ∃ z, tags8_92 z = .privatePt i j) i ⟨j, h⟩

/-- The board 8_92 has no model. -/
theorem refuted8_92 {X : Type} {R : C.Rep X} (M : board8_92.Model C R) : False :=
  false_of_good (last := 674)
    ((good_zero M db8_92 13).extendTo part8_92_0 (n := 675) rfl)
    (by decide +kernel)

/-- The chart 8_92 is impossible. -/
theorem absent8_92 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 8 0x1c1c014030000000000) : False := by
  classical
  obtain ⟨h⟩ := select R x chart
  obtain ⟨s⟩ := selectShared h pairs8_92 (by decide +kernel)
  obtain ⟨_, ⟨F⟩⟩ := frames h s
  exact refuted8_92 (rawModel index8_92 F (by decide +kernel) (by decide +kernel))

end RACatalog.S4N0.RA2997
