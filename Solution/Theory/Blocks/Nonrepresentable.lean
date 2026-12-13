/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module

public import Solution.Theory.Blocks.Reduction
public import Solution.Theory.Blocks.ThreeSteps

/-!
# Non-representability of the integral relation algebra 1041 of 1316
-/

@[expose] public section

namespace RACatalog.S2N1.Blocks.RA1041

open Cslib.RelationAlgebra IntegralAtom

/-- Any representation would induce a three-block chart. Such a chart
cannot supply all the required witnesses. -/
theorem not_representable : ¬ Representable (ComplexAlgebra ra1041) := by
  intro h
  obtain ⟨X, inst, ⟨M⟩⟩ :=
    (show C.Sound ra1041 from cycleCodeSound _).representable_iff.mp h
  obtain ⟨R⟩ := (chart M).from_chart
  exact Three.impossible R

end RACatalog.S2N1.Blocks.RA1041
