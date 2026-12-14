/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module

public import Solution.Theory.Blocks.TransposeSteps
public import Solution.Theory.Blocks.ThreeSteps

/-!
# Non-representability of the integral relation algebra 1020 of 1316
-/

@[expose] public section

namespace RACatalog.S2N1.Blocks.RA1020

open Cslib.RelationAlgebra IntegralAtom Encoding

/-- Any representation would induce a three-block chart. Such a chart
cannot supply all the required witnesses. -/
theorem not_representable : ¬ Representable (ComplexAlgebra ra1020) := by
  intro h
  obtain ⟨X, inst, ⟨M⟩⟩ :=
    sound1020.representable_iff.mp h
  have no : (chart M).Restriction 1 := by
    intro x y xy ne i j k ij ik jk
    exact Pair.noMixed ⟨chart M, x, y, xy, ne⟩ ij ik jk
  obtain ⟨R⟩ := (chart M).from_chart no
  exact Three.impossible R

end RACatalog.S2N1.Blocks.RA1020
