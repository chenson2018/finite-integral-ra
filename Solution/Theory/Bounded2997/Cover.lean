/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997.ChartChecks
public import Solution.Theory.Bounded2997.Shells

/-!
# Every point of a representation of $2997_{3013}$ has a hard chart

A point with `f` far points has a chart by a graph of a census on `f` vertices
(`Solution.Theory.Bounded2997.Scene.indexed`). When every chart by a graph of the census is
either impossible or one of the hard charts of `Solution.Theory.Bounded2997.Shells`, every point
with `f` far points is `Hard` (`covered_of`). The number of far points is between four and ten,
so this for each such `f` makes every point `Hard` (`all_hard`). The checks of the graphs of the
census are generated.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded

/-- Every point with `f` far points in a representation of $2997_{3013}$ is `Hard`. -/
def Covered (f : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] (R : C.Rep X) (x : X), (shell R x 4).card = f → Hard R x

/-- The points with `f` far points are `Hard` when every chart by a graph of a census on `f`
vertices gives a hard chart. -/
theorem covered_of {bank : Bank ℕ} {count f : ℕ} (census : Universal bank count f)
    (keep : ∀ j, j < count → ∀ {X : Type} [Fintype X] (R : C.Rep X) (x : X),
      Chart R x f (bank.read j) → Hard R x) : Covered f := by
  intro X _ R x size
  obtain ⟨j, hj, ⟨chart⟩⟩ := indexed R x bank count (size ▸ census) (someFar R x)
  rw [size] at chart
  exact keep j hj R x chart

/-- Every point is `Hard`. -/
theorem all_hard (cover : ∀ f, 4 ≤ f → f ≤ 10 → Covered f) {X : Type} [Fintype X] (R : C.Rep X)
    (x : X) : Hard R x :=
  cover _ (fourFar R x) (far_bound R x) R x rfl

end Bounded2997

end Cslib.RelationAlgebra
