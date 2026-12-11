/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair0
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair1
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair2
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair3
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair4
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair5
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair6
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair7
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair8
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair9
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair10
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair11
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Pair12

/-!
# No representation of $2997_{3013}$ has 34 points

By the trace certificate `cert34` (`Solution.Theory.TraceCertificate`), given the facts
`traceLimits`, the possible profiles of the points and the possible lists `traceHists` of far
entries.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace

/-- The pair checks of the order of 34 points. -/
theorem pairs34 : order34.Pairs :=
  PairsOK.cons pair34_0 <| PairsOK.cons pair34_1 <| PairsOK.cons pair34_2 <| PairsOK.cons pair34_3
      <| PairsOK.cons pair34_4 <| PairsOK.cons pair34_5 <| PairsOK.cons pair34_6 <| PairsOK.cons
      pair34_7 <| PairsOK.cons pair34_8 <| PairsOK.cons pair34_9 <| PairsOK.cons pair34_10 <|
      PairsOK.cons pair34_11 <| PairsOK.cons pair34_12 <| PairsOK.nil

/-- No labelling of 34 points with the facts `traceLimits`, whose points have the profiles
`(8, 10, 10)`, `(9, 9, 10)`, `(9, 10, 9)`, `(10, 8, 10)`, `(10, 9, 9)`, `(10, 10,
    8)` and lists of far entries in `traceHists`, exists. -/
theorem trace34 {X : Type*} [Fintype X] {L : X → X → Fin 5} (w : World traceLimits L)
    (size : Fintype.card X = 34) (allowed : ∀ x, sample L x ∈ [(8, 10, 10), (9, 9, 10), (9, 10, 9),
        (10, 8, 10), (10, 9, 9), (10, 10, 8)])
    (far : ∀ x, ∃ h ∈ traceHists, FarHist L x h) (x₀ : X) : False :=
  order34.impossible check34 pairs34 w size allowed far x₀

end RACatalog.S4N0.RA2997
