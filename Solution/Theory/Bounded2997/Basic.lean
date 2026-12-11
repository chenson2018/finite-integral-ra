/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.BoundedStars

/-!
# The atom structure of $2997_{3013}$

The algebra $2997_{3013}$ has the atoms `a, b, c, d` (coded `1` to `4`), all symmetric. Its atoms
satisfy `Solution.Theory.BoundedStars.Laws` with the star atom `c` and the far atom `d`, so that a
representation is finite and each point has four or five `c`-neighbours. This file fixes the code
`C` and the roles `P` of the atoms used by the files of `Solution.Theory.Bounded2997`, and the
shells of a point.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded Finset

/-- The code of the atom structure of $2997_{3013}$. -/
abbrev C : CycleCode := ⟨5, IntegralAtom.convCode 4, 0xfb7bd0b1fde47bdbf13def745041041⟩

/-- The roles of the atoms: `a`, `b`, the star atom `c` and the far atom `d`. -/
abbrev P : Colors := ⟨1, 2, 3, 4⟩

theorem laws : Laws C P := by decide +kernel

/-- The points at the atom `a` from `x`. -/
abbrev shell {X : Type} [Fintype X] (R : C.Rep X) (x : X) (a : ℕ) : Finset X :=
  univ.filter fun y => R.L x y = a

theorem mem_shell {X : Type} [Fintype X] (R : C.Rep X) (x y : X) (a : ℕ) :
    y ∈ shell R x a ↔ R.L x y = a := by
  simp

/-- The star neighbours of a point in a representation are at most five. -/
theorem star_le {X : Type} [Fintype X] (R : C.Rep X) (x : X) : (shell R x 3).card ≤ 5 := by
  have h := (valency (graph R laws) x).2
  simpa [Nbr, Fintype.card_subtype] using h

/-- The star neighbours of a point in a representation are at least four. -/
theorem le_star {X : Type} [Fintype X] (R : C.Rep X) (x : X) : 4 ≤ (shell R x 3).card := by
  have h := (valency (graph R laws) x).1
  simpa [Nbr, Fintype.card_subtype] using h

end Bounded2997

end Cslib.RelationAlgebra
