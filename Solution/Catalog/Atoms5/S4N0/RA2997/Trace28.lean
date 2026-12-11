/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace28.Pair0
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace28.Pair1
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace28.Pair2
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace28.Pair3

/-!
# No representation of $2997_{3013}$ has 28 points

By the trace certificate `cert28` (`Solution.Theory.TraceCertificate`), given the facts
`traceLimits`, the possible profiles of the points and the possible lists `traceHists` of far
entries.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace

/-- The pair checks of the order of 28 points. -/
theorem pairs28 : order28.Pairs :=
  PairsOK.cons pair28_0 <| PairsOK.cons pair28_1 <| PairsOK.cons pair28_2 <| PairsOK.cons pair28_3
      <| PairsOK.nil

/-- No labelling of 28 points with the facts `traceLimits`, whose points have the profiles
`(7, 7, 8)`, `(7, 8, 7)`, `(8, 7, 7)` and lists of far entries in `traceHists`, exists. -/
theorem trace28 {X : Type*} [Fintype X] {L : X → X → Fin 5} (w : World traceLimits L)
    (size : Fintype.card X = 28) (allowed : ∀ x, sample L x ∈ [(7, 7, 8), (7, 8, 7), (8, 7, 7)])
    (far : ∀ x, ∃ h ∈ traceHists, FarHist L x h) (x₀ : X) : False :=
  order28.impossible check28 pairs28 w size allowed far x₀

end RACatalog.S4N0.RA2997
