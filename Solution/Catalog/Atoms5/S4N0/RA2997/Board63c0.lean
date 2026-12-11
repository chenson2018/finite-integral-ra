/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board63c0.Part0

/-!
# The board 63c0 of $2997_{3013}$ has no model

The board 63c0 has no model,
    and the profiles of the shared frames of the chart `SixThree` are impossible: each profile
    `SixThree.K m` of a shared frame gives a model of the board,
    for the representation in which the atoms `a` and `b` are exchanged or not (`coloredModel`).
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The board 63c0 has no model. -/
theorem refuted63c0 {X : Type} {R : C.Rep X} (M : board63c0.Model C R) : False :=
  false_of_good (last := 0)
    ((good_zero M db63c0 1).extendTo part63c0_0 (n := 1) rfl)
    (by decide +kernel)

/-- The names of the frame of the names of the board 63c0 for the profile 0. -/
def tags63c0_0 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 2, .near 4, .near 1, .near 3, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .joint 0, .joint 1, .joint 2, .joint 3, .privatePt 0 1, .privatePt 0 0,
      .privatePt 1 1, .privatePt 1 0, .privatePt 2 1, .privatePt 2 0, .privatePt 3 1,
      .privatePt 3 0, .privatePt 4 1, .privatePt 4 0, .privatePt 5 1, .privatePt 5 0]

/-- The names of the board 63c0 for the profile 0. -/
def index63c0_0 : SharedIndex 6 4 SixThree.P SixThree.g board63c0 where
  tag := tags63c0_0
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c0_0 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c0_0 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c0_0 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c0_0 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c0_0 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c0_0 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 0 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern0 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 0).color t) : False :=
  refuted63c0 (coloredModel index63c0_0 F (SixThree.K 0).color true h (by decide +kernel)
    (by decide +kernel))

/-- The names of the frame of the names of the board 63c0 for the profile 15. -/
def tags63c0_15 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .joint 0, .joint 1, .joint 2, .joint 3, .privatePt 0 0, .privatePt 0 1,
      .privatePt 1 0, .privatePt 1 1, .privatePt 2 0, .privatePt 2 1, .privatePt 3 0,
      .privatePt 3 1, .privatePt 4 0, .privatePt 4 1, .privatePt 5 0, .privatePt 5 1]

/-- The names of the board 63c0 for the profile 15. -/
def index63c0_15 : SharedIndex 6 4 SixThree.P SixThree.g board63c0 where
  tag := tags63c0_15
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c0_15 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c0_15 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c0_15 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c0_15 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c0_15 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c0_15 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 15 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern15 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 15).color t) : False :=
  refuted63c0 (coloredModel index63c0_15 F (SixThree.K 15).color false h (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
