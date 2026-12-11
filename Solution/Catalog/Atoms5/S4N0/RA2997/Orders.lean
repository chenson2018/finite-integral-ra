/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace28
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34

/-!
# The numbers of points of a representation of $2997_{3013}$

The trace certificates `trace<n>` exclude the representations with `n` points in the form of
`Bounded2997.TraceExcluded`: the degree sequences of the hard charts are among the lists of far
entries `traceHists` of the certificates.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace Bounded2997

/-- The degree sequences of the hard charts are lists of far entries of the certificates. -/
theorem hists_sub : ∀ h ∈ hists, h ∈ traceHists := by
  decide +kernel

/-- No representation with 28 points. -/
theorem excluded28 : TraceExcluded 28 Profiles28 := fun w size allowed far x =>
  trace28 w size allowed (fun y => (far y).imp fun _ h => ⟨hists_sub _ h.1, h.2⟩) x

/-- No representation with 30 points. -/
theorem excluded30 : TraceExcluded 30 Profiles30 := fun w size allowed far x =>
  trace30 w size allowed (fun y => (far y).imp fun _ h => ⟨hists_sub _ h.1, h.2⟩) x

/-- No representation with 32 points. -/
theorem excluded32 : TraceExcluded 32 Profiles32 := fun w size allowed far x =>
  trace32 w size allowed (fun y => (far y).imp fun _ h => ⟨hists_sub _ h.1, h.2⟩) x

/-- No representation with 34 points. -/
theorem excluded34 : TraceExcluded 34 Profiles34 := fun w size allowed far x =>
  trace34 w size allowed (fun y => (far y).imp fun _ h => ⟨hists_sub _ h.1, h.2⟩) x

end RACatalog.S4N0.RA2997
