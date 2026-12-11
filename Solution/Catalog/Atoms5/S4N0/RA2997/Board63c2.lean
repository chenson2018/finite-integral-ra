/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board63c2.Part1

/-!
# The board 63c2 of $2997_{3013}$ has no model

The board 63c2 has no model,
    and the profiles of the shared frames of the chart `SixThree` are impossible: each profile
    `SixThree.K m` of a shared frame gives a model of the board,
    for the representation in which the atoms `a` and `b` are exchanged or not (`coloredModel`).
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The board 63c2 has no model. -/
theorem refuted63c2 {X : Type} {R : C.Rep X} (M : board63c2.Model C R) : False :=
  false_of_good (last := 2732)
    (((good_zero M db63c2 13).extendTo part63c2_0 (n := 2671) rfl).extendTo part63c2_1
        (n := 2733) rfl)
    (by decide +kernel)

/-- The names of the frame of the names of the board 63c2 for the profile 3. -/
def tags63c2_3 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .joint 0, .joint 1, .joint 2, .joint 3, .privatePt 0 0, .privatePt 0 1,
      .privatePt 1 0, .privatePt 1 1, .privatePt 2 0, .privatePt 2 1, .privatePt 3 0,
      .privatePt 3 1, .privatePt 4 0, .privatePt 4 1, .privatePt 5 0, .privatePt 5 1]

/-- The names of the board 63c2 for the profile 3. -/
def index63c2_3 : SharedIndex 6 4 SixThree.P SixThree.g board63c2 where
  tag := tags63c2_3
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c2_3 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c2_3 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c2_3 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c2_3 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c2_3 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c2_3 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 3 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern3 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 3).color t) : False :=
  refuted63c2 (coloredModel index63c2_3 F (SixThree.K 3).color false h (by decide +kernel)
    (by decide +kernel))

/-- The names of the frame of the names of the board 63c2 for the profile 5. -/
def tags63c2_5 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 2, .far 3, .far 0, .far 1, .far 5,
      .far 4, .joint 0, .joint 2, .joint 1, .joint 3, .privatePt 2 0, .privatePt 2 1,
      .privatePt 3 0, .privatePt 3 1, .privatePt 0 0, .privatePt 0 1, .privatePt 1 0,
      .privatePt 1 1, .privatePt 5 0, .privatePt 5 1, .privatePt 4 0, .privatePt 4 1]

/-- The names of the board 63c2 for the profile 5. -/
def index63c2_5 : SharedIndex 6 4 SixThree.P SixThree.g board63c2 where
  tag := tags63c2_5
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c2_5 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c2_5 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c2_5 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c2_5 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c2_5 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c2_5 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 5 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern5 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 5).color t) : False :=
  refuted63c2 (coloredModel index63c2_5 F (SixThree.K 5).color false h (by decide +kernel)
    (by decide +kernel))

/-- The names of the frame of the names of the board 63c2 for the profile 10. -/
def tags63c2_10 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 2, .near 4, .near 1, .near 3, .far 2, .far 3, .far 0, .far 1, .far 5,
      .far 4, .joint 0, .joint 2, .joint 1, .joint 3, .privatePt 2 1, .privatePt 2 0,
      .privatePt 3 1, .privatePt 3 0, .privatePt 0 1, .privatePt 0 0, .privatePt 1 1,
      .privatePt 1 0, .privatePt 5 1, .privatePt 5 0, .privatePt 4 1, .privatePt 4 0]

/-- The names of the board 63c2 for the profile 10. -/
def index63c2_10 : SharedIndex 6 4 SixThree.P SixThree.g board63c2 where
  tag := tags63c2_10
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c2_10 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c2_10 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c2_10 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c2_10 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c2_10 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c2_10 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 10 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern10 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 10).color t) : False :=
  refuted63c2 (coloredModel index63c2_10 F (SixThree.K 10).color true h (by decide +kernel)
    (by decide +kernel))

/-- The names of the frame of the names of the board 63c2 for the profile 12. -/
def tags63c2_12 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 2, .near 4, .near 1, .near 3, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .joint 0, .joint 1, .joint 2, .joint 3, .privatePt 0 1, .privatePt 0 0,
      .privatePt 1 1, .privatePt 1 0, .privatePt 2 1, .privatePt 2 0, .privatePt 3 1,
      .privatePt 3 0, .privatePt 4 1, .privatePt 4 0, .privatePt 5 1, .privatePt 5 0]

/-- The names of the board 63c2 for the profile 12. -/
def index63c2_12 : SharedIndex 6 4 SixThree.P SixThree.g board63c2 where
  tag := tags63c2_12
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c2_12 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c2_12 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c2_12 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c2_12 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c2_12 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c2_12 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 12 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern12 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 12).color t) : False :=
  refuted63c2 (coloredModel index63c2_12 F (SixThree.K 12).color true h (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
