/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_45.Part0

/-!
# The board 8_45 of $2997_{3013}$ has no model

The board 8_45 has no model, and the chart are impossible: the chart gives a shared frame
    (`frames`), which gives a model of the board (`rawModel`).
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The pairs of far points of the chart 8_45 with a shared outside neighbour. -/
abbrev pairs8_45 : Pairs 8 9 :=
  ⟨![0, 1, 1, 2, 2, 2, 3, 3, 4], ![2, 3, 4, 3, 4, 5, 4, 5, 6]⟩

/-- The names of the frame of the names of the board 8_45. -/
def tags8_45 : Fin 29 → Name 8 9 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .far 6, .far 7, .joint 0, .joint 1, .joint 2, .joint 3, .joint 4, .joint 5, .joint 6,
      .joint 7, .joint 8, .privatePt 0 0, .privatePt 1 0, .privatePt 5 0, .privatePt 6 0,
      .privatePt 7 0, .privatePt 7 1]

/-- The names of the board 8_45. -/
def index8_45 : SharedIndex 8 9 pairs8_45 0x1240600c010000000000 board8_45 where
  tag := tags8_45
  valid := by
    change ∀ z : Fin 29, live pairs8_45 0x1240600c010000000000 (tags8_45 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags8_45 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags8_45 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 8, ∃ z, tags8_45 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 9, ∃ z, tags8_45 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 8, ∀ j : Fin
          (privateCount pairs8_45 0x1240600c010000000000 i),
        ∃ z, tags8_45 z = .privatePt i j) i ⟨j, h⟩

/-- The board 8_45 has no model. -/
theorem refuted8_45 {X : Type} {R : C.Rep X} (M : board8_45.Model C R) : False :=
  false_of_good (last := 1173)
    ((good_zero M db8_45 13).extendTo part8_45_0 (n := 1174) rfl)
    (by decide +kernel)

/-- The chart 8_45 is impossible. -/
theorem absent8_45 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 8 0x1240600c010000000000) : False := by
  classical
  obtain ⟨h⟩ := select R x chart
  obtain ⟨s⟩ := selectShared h pairs8_45 (by decide +kernel)
  obtain ⟨_, ⟨F⟩⟩ := frames h s
  exact refuted8_45 (rawModel index8_45 F (by decide +kernel) (by decide +kernel))

end RACatalog.S4N0.RA2997
