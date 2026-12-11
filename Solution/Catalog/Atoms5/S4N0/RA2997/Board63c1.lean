/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board63c1.Part0

/-!
# The board 63c1 of $2997_{3013}$ has no model

The board 63c1 has no model,
    and the profiles of the shared frames of the chart `SixThree` are impossible: each profile
    `SixThree.K m` of a shared frame gives a model of the board,
    for the representation in which the atoms `a` and `b` are exchanged or not (`coloredModel`).
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The board 63c1 has no model. -/
theorem refuted63c1 {X : Type} {R : C.Rep X} (M : board63c1.Model C R) : False :=
  false_of_good (last := 1291)
    ((good_zero M db63c1 13).extendTo part63c1_0 (n := 1292) rfl)
    (by decide +kernel)

/-- The names of the frame of the names of the board 63c1 for the profile 1. -/
def tags63c1_1 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 2, .near 4, .near 1, .near 3, .far 1, .far 0, .far 3, .far 2, .far 4,
      .far 5, .joint 3, .joint 2, .joint 1, .joint 0, .privatePt 1 1, .privatePt 1 0,
      .privatePt 0 1, .privatePt 0 0, .privatePt 3 1, .privatePt 3 0, .privatePt 2 1,
      .privatePt 2 0, .privatePt 4 1, .privatePt 4 0, .privatePt 5 1, .privatePt 5 0]

/-- The names of the board 63c1 for the profile 1. -/
def index63c1_1 : SharedIndex 6 4 SixThree.P SixThree.g board63c1 where
  tag := tags63c1_1
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c1_1 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c1_1 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c1_1 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c1_1 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c1_1 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c1_1 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 1 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern1 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 1).color t) : False :=
  refuted63c1 (coloredModel index63c1_1 F (SixThree.K 1).color true h (by decide +kernel)
    (by decide +kernel))

/-- The names of the frame of the names of the board 63c1 for the profile 2. -/
def tags63c1_2 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 2, .near 4, .near 1, .near 3, .far 1, .far 0, .far 2, .far 3, .far 4,
      .far 5, .joint 2, .joint 3, .joint 0, .joint 1, .privatePt 1 1, .privatePt 1 0,
      .privatePt 0 1, .privatePt 0 0, .privatePt 2 1, .privatePt 2 0, .privatePt 3 1,
      .privatePt 3 0, .privatePt 4 1, .privatePt 4 0, .privatePt 5 1, .privatePt 5 0]

/-- The names of the board 63c1 for the profile 2. -/
def index63c1_2 : SharedIndex 6 4 SixThree.P SixThree.g board63c1 where
  tag := tags63c1_2
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c1_2 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c1_2 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c1_2 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c1_2 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c1_2 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c1_2 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 2 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern2 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 2).color t) : False :=
  refuted63c1 (coloredModel index63c1_2 F (SixThree.K 2).color true h (by decide +kernel)
    (by decide +kernel))

/-- The names of the frame of the names of the board 63c1 for the profile 4. -/
def tags63c1_4 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 2, .near 4, .near 1, .near 3, .far 0, .far 1, .far 3, .far 2, .far 4,
      .far 5, .joint 1, .joint 0, .joint 3, .joint 2, .privatePt 0 1, .privatePt 0 0,
      .privatePt 1 1, .privatePt 1 0, .privatePt 3 1, .privatePt 3 0, .privatePt 2 1,
      .privatePt 2 0, .privatePt 4 1, .privatePt 4 0, .privatePt 5 1, .privatePt 5 0]

/-- The names of the board 63c1 for the profile 4. -/
def index63c1_4 : SharedIndex 6 4 SixThree.P SixThree.g board63c1 where
  tag := tags63c1_4
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c1_4 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c1_4 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c1_4 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c1_4 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c1_4 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c1_4 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 4 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern4 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 4).color t) : False :=
  refuted63c1 (coloredModel index63c1_4 F (SixThree.K 4).color true h (by decide +kernel)
    (by decide +kernel))

/-- The names of the frame of the names of the board 63c1 for the profile 7. -/
def tags63c1_7 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .joint 0, .joint 1, .joint 2, .joint 3, .privatePt 0 0, .privatePt 0 1,
      .privatePt 1 0, .privatePt 1 1, .privatePt 2 0, .privatePt 2 1, .privatePt 3 0,
      .privatePt 3 1, .privatePt 4 0, .privatePt 4 1, .privatePt 5 0, .privatePt 5 1]

/-- The names of the board 63c1 for the profile 7. -/
def index63c1_7 : SharedIndex 6 4 SixThree.P SixThree.g board63c1 where
  tag := tags63c1_7
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c1_7 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c1_7 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c1_7 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c1_7 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c1_7 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c1_7 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 7 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern7 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 7).color t) : False :=
  refuted63c1 (coloredModel index63c1_7 F (SixThree.K 7).color false h (by decide +kernel)
    (by decide +kernel))

/-- The names of the frame of the names of the board 63c1 for the profile 8. -/
def tags63c1_8 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 2, .near 4, .near 1, .near 3, .far 0, .far 1, .far 2, .far 3, .far 4,
      .far 5, .joint 0, .joint 1, .joint 2, .joint 3, .privatePt 0 1, .privatePt 0 0,
      .privatePt 1 1, .privatePt 1 0, .privatePt 2 1, .privatePt 2 0, .privatePt 3 1,
      .privatePt 3 0, .privatePt 4 1, .privatePt 4 0, .privatePt 5 1, .privatePt 5 0]

/-- The names of the board 63c1 for the profile 8. -/
def index63c1_8 : SharedIndex 6 4 SixThree.P SixThree.g board63c1 where
  tag := tags63c1_8
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c1_8 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c1_8 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c1_8 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c1_8 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c1_8 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c1_8 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 8 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern8 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 8).color t) : False :=
  refuted63c1 (coloredModel index63c1_8 F (SixThree.K 8).color true h (by decide +kernel)
    (by decide +kernel))

/-- The names of the frame of the names of the board 63c1 for the profile 11. -/
def tags63c1_11 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 0, .far 1, .far 3, .far 2, .far 4,
      .far 5, .joint 1, .joint 0, .joint 3, .joint 2, .privatePt 0 0, .privatePt 0 1,
      .privatePt 1 0, .privatePt 1 1, .privatePt 3 0, .privatePt 3 1, .privatePt 2 0,
      .privatePt 2 1, .privatePt 4 0, .privatePt 4 1, .privatePt 5 0, .privatePt 5 1]

/-- The names of the board 63c1 for the profile 11. -/
def index63c1_11 : SharedIndex 6 4 SixThree.P SixThree.g board63c1 where
  tag := tags63c1_11
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c1_11 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c1_11 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c1_11 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c1_11 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c1_11 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c1_11 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 11 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern11 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 11).color t) : False :=
  refuted63c1 (coloredModel index63c1_11 F (SixThree.K 11).color false h (by decide +kernel)
    (by decide +kernel))

/-- The names of the frame of the names of the board 63c1 for the profile 13. -/
def tags63c1_13 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 1, .far 0, .far 2, .far 3, .far 4,
      .far 5, .joint 2, .joint 3, .joint 0, .joint 1, .privatePt 1 0, .privatePt 1 1,
      .privatePt 0 0, .privatePt 0 1, .privatePt 2 0, .privatePt 2 1, .privatePt 3 0,
      .privatePt 3 1, .privatePt 4 0, .privatePt 4 1, .privatePt 5 0, .privatePt 5 1]

/-- The names of the board 63c1 for the profile 13. -/
def index63c1_13 : SharedIndex 6 4 SixThree.P SixThree.g board63c1 where
  tag := tags63c1_13
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c1_13 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c1_13 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c1_13 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c1_13 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c1_13 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c1_13 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 13 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern13 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 13).color t) : False :=
  refuted63c1 (coloredModel index63c1_13 F (SixThree.K 13).color false h (by decide +kernel)
    (by decide +kernel))

/-- The names of the frame of the names of the board 63c1 for the profile 14. -/
def tags63c1_14 : Fin 28 → Name 6 4 :=
  ![.root, .near 0, .near 1, .near 2, .near 3, .near 4, .far 1, .far 0, .far 3, .far 2, .far 4,
      .far 5, .joint 3, .joint 2, .joint 1, .joint 0, .privatePt 1 0, .privatePt 1 1,
      .privatePt 0 0, .privatePt 0 1, .privatePt 3 0, .privatePt 3 1, .privatePt 2 0,
      .privatePt 2 1, .privatePt 4 0, .privatePt 4 1, .privatePt 5 0, .privatePt 5 1]

/-- The names of the board 63c1 for the profile 14. -/
def index63c1_14 : SharedIndex 6 4 SixThree.P SixThree.g board63c1 where
  tag := tags63c1_14
  valid := by
    change ∀ z : Fin 28, live SixThree.P SixThree.g (tags63c1_14 z)
    decide +kernel
  onto := by
    intro t h
    cases t with
    | root => exact (by decide +kernel : ∃ z, tags63c1_14 z = .root)
    | near i => exact (by decide +kernel : ∀ i : Fin 5, ∃ z, tags63c1_14 z = .near i) i
    | far i => exact (by decide +kernel : ∀ i : Fin 6, ∃ z, tags63c1_14 z = .far i) i
    | joint s => exact (by decide +kernel : ∀ s : Fin 4, ∃ z, tags63c1_14 z = .joint s) s
    | privatePt i j =>
      exact (by decide +kernel : ∀ i : Fin 6, ∀ j : Fin (privateCount SixThree.P SixThree.g i),
        ∃ z, tags63c1_14 z = .privatePt i j) i ⟨j, h⟩

/-- The profile 14 of the shared frames of the chart `SixThree` is impossible. -/
theorem pattern14 {X : Type} {R : C.Rep X} {Q : Profile 6 4}
    (F : SharedFrame R SixThree.P SixThree.g Q)
    (h : ∀ t, live SixThree.P SixThree.g t → Q.color t = (SixThree.K 14).color t) : False :=
  refuted63c1 (coloredModel index63c1_14 F (SixThree.K 14).color false h (by decide +kernel)
    (by decide +kernel))

end RACatalog.S4N0.RA2997
