/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board63c3.Part1

/-!
# The board 63c3 of $2997_{3013}$ has no model

The board 63c3 has no model,
    and the profiles of the shared frames of the chart `SixThree` are impossible: each profile
    `SixThree.K m` of a shared frame gives a model of the board,
    for the representation in which the atoms `a` and `b` are exchanged or not (`coloredModel`).
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The board 63c3 has no model. -/
theorem refuted63c3 {X : Type} {R : C.Rep X} (M : board63c3.Model C R) : False :=
  false_of_good (last := 4282)
    (((good_zero M db63c3 13).extendTo part63c3_0 (n := 3677) rfl).extendTo part63c3_1
        (n := 4283) rfl)
    (by decide +kernel)

/-- The names of the frame of the names of the board 63c3 for the profile 6. -/
def tags63c3_6 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 2, .near 4, .near 1, .near 3, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .joint 0, .joint 1, .joint 2, .joint 3, .privatePt 0 1, .privatePt 0 0,
      .privatePt 1 1, .privatePt 1 0, .privatePt 2 1, .privatePt 2 0, .privatePt 3 1,
      .privatePt 3 0, .privatePt 4 1, .privatePt 4 0, .privatePt 5 1, .privatePt 5 0]

/-- The names of the board 63c3 for the profile 6. -/
def index63c3_6 : SharedIndex 6 4 SixThree.P SixThree.g board63c3 where
  tag := tags63c3_6
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c3_6 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c3_6 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c3_6 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c3_6 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c3_6 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c3_6 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 6 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern6 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 6).color t) : False :=
  refuted63c3 (coloredModel index63c3_6 F (SixThree.K 6).color true h (by decide +kernel)
    (by decide +kernel))

/-- The names of the frame of the names of the board 63c3 for the profile 9. -/
def tags63c3_9 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .joint 0, .joint 1, .joint 2, .joint 3, .privatePt 0 0, .privatePt 0 1,
      .privatePt 1 0, .privatePt 1 1, .privatePt 2 0, .privatePt 2 1, .privatePt 3 0,
      .privatePt 3 1, .privatePt 4 0, .privatePt 4 1, .privatePt 5 0, .privatePt 5 1]

/-- The names of the board 63c3 for the profile 9. -/
def index63c3_9 : SharedIndex 6 4 SixThree.P SixThree.g board63c3 where
  tag := tags63c3_9
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c3_9 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c3_9 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c3_9 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c3_9 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c3_9 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c3_9 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 9 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern9 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 9).color t) : False :=
  refuted63c3 (coloredModel index63c3_9 F (SixThree.K 9).color false h (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
