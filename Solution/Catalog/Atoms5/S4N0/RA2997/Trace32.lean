/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair0
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair1
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair2
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair3
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair4
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair5
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair6
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair7
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair8
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair9
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair10
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair11
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair12
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair13
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair14
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair15
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair16
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair17
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair18
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair19
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Pair20

/-!
# No representation of $2997_{3013}$ has 32 points

By the trace certificate `cert32` (`Solution.Theory.TraceCertificate`), given the facts
`traceLimits`, the possible profiles of the points and the possible lists `traceHists` of far
entries.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace

/-- The pair checks of the order of 32 points. -/
theorem pairs32 : order32.Pairs :=
  PairsOK.cons pair32_0 <| PairsOK.cons pair32_1 <| PairsOK.cons pair32_2 <| PairsOK.cons pair32_3
      <| PairsOK.cons pair32_4 <| PairsOK.cons pair32_5 <| PairsOK.cons pair32_6 <| PairsOK.cons
      pair32_7 <| PairsOK.cons pair32_8 <| PairsOK.cons pair32_9 <| PairsOK.cons pair32_10 <|
      PairsOK.cons pair32_11 <| PairsOK.cons pair32_12 <| PairsOK.cons pair32_13 <| PairsOK.cons
      pair32_14 <| PairsOK.cons pair32_15 <| PairsOK.cons pair32_16 <| PairsOK.cons pair32_17 <|
      PairsOK.cons pair32_18 <| PairsOK.cons pair32_19 <| PairsOK.cons pair32_20 <| PairsOK.nil

/-- No labelling of 32 points with the facts `traceLimits`, whose points have the profiles
`(8, 8, 10)`, `(8, 9, 9)`, `(8, 10, 8)`, `(9, 8, 9)`, `(9, 9, 8)`, `(9, 10, 7)`, `(10, 8, 8)`,
    `(10, 9, 7)` and lists of far entries in `traceHists`, exists. -/
theorem trace32 {X : Type*} [Fintype X] {L : X → X → Fin 5} (w : World traceLimits L)
    (size : Fintype.card X = 32) (allowed : ∀ x, sample L x ∈ [(8, 8, 10), (8, 9, 9), (8, 10, 8),
        (9, 8, 9), (9, 9, 8), (9, 10, 7), (10, 8, 8), (10, 9, 7)])
    (far : ∀ x, ∃ h ∈ traceHists, FarHist L x h) (x₀ : X) : False :=
  order32.impossible check32 pairs32 w size allowed far x₀

end RACatalog.S4N0.RA2997
