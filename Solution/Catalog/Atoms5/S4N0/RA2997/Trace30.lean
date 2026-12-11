/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair0
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair1
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair2
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair3
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair4
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair5
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair6
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair7
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair8
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair9
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair10
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair11
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair12
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair13
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair14
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair15
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair16
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair17
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair18
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair19
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair20
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair21
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair22
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair23
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair24
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair25
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair26
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair27
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair28
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair29
public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace30.Pair30

/-!
# No representation of $2997_{3013}$ has 30 points

By the trace certificate `cert30` (`Solution.Theory.TraceCertificate`), given the facts
`traceLimits`, the possible profiles of the points and the possible lists `traceHists` of far
entries.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace

/-- The pair checks of the order of 30 points. -/
theorem pairs30 : order30.Pairs :=
  PairsOK.cons pair30_0 <| PairsOK.cons pair30_1 <| PairsOK.cons pair30_2 <| PairsOK.cons pair30_3
      <| PairsOK.cons pair30_4 <| PairsOK.cons pair30_5 <| PairsOK.cons pair30_6 <| PairsOK.cons
      pair30_7 <| PairsOK.cons pair30_8 <| PairsOK.cons pair30_9 <| PairsOK.cons pair30_10 <|
      PairsOK.cons pair30_11 <| PairsOK.cons pair30_12 <| PairsOK.cons pair30_13 <| PairsOK.cons
      pair30_14 <| PairsOK.cons pair30_15 <| PairsOK.cons pair30_16 <| PairsOK.cons pair30_17 <|
      PairsOK.cons pair30_18 <| PairsOK.cons pair30_19 <| PairsOK.cons pair30_20 <| PairsOK.cons
      pair30_21 <| PairsOK.cons pair30_22 <| PairsOK.cons pair30_23 <| PairsOK.cons pair30_24 <|
      PairsOK.cons pair30_25 <| PairsOK.cons pair30_26 <| PairsOK.cons pair30_27 <| PairsOK.cons
      pair30_28 <| PairsOK.cons pair30_29 <| PairsOK.cons pair30_30 <| PairsOK.nil

/-- No labelling of 30 points with the facts `traceLimits`, whose points have the profiles
`(7, 7, 10)`, `(7, 8, 9)`, `(7, 9, 8)`, `(7, 10, 7)`, `(8, 7, 9)`, `(8, 8, 8)`, `(8, 9, 7)`, `(9,
    7, 8)`, `(9, 8, 7)`, `(10, 7, 7)` and lists of far entries in `traceHists`, exists. -/
theorem trace30 {X : Type*} [Fintype X] {L : X → X → Fin 5} (w : World traceLimits L)
    (size : Fintype.card X = 30) (allowed : ∀ x, sample L x ∈ [(7, 7, 10), (7, 8, 9), (7, 9, 8),
        (7, 10, 7), (8, 7, 9), (8, 8, 8), (8, 9, 7), (9, 7, 8), (9, 8, 7), (10, 7, 7)])
    (far : ∀ x, ∃ h ∈ traceHists, FarHist L x h) (x₀ : X) : False :=
  order30.impossible check30 pairs30 w size allowed far x₀

end RACatalog.S4N0.RA2997
