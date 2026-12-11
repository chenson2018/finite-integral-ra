/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.TraceCertificate
public import Solution.Theory.CycleCode

/-!
# Facts for the trace certificates of $2997_{3013}$

The facts about the intersection tables of a representation of $2997_{3013}$ that the trace
certificates use (`Solution.Theory.TraceCertificate`): the positive entries are given by the
cycles of the code, the row of the star atom `3` has the bounds `traceLow` and `traceHigh`, and
the far points of a point have at least `traceFarLow f` star neighbours among the far points
when there are `f` of them. The possible lists of these numbers are `traceHists`, the degree
sequences of the graphs of the star atom on the far points.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace

/-- The code of the atom structure. -/
abbrev traceCode : CycleCode := ⟨5, IntegralAtom.convCode 4, 0xfb7bd0b1fde47bdbf13def745041041⟩

/-- Lower bounds of the entries `(3, j)` of the table of a pair with the label `k`. -/
def traceLow : Fin 5 → Fin 5 → ℕ := ![![0, 0, 0, 5, 0], ![0, 1, 1, 1, 1], ![0, 1, 1, 1, 1], ![1, 2,
    2, 0, 0], ![0, 1, 1, 0, 1]]

/-- Upper bounds of the entries `(3, j)` of the table of a pair with the label `k`. -/
def traceHigh : Fin 5 → Fin 5 → ℕ := ![![0, 0, 0, 5, 0], ![0, 2, 2, 2, 2], ![0, 2, 2, 2, 2], ![1,
    2, 2, 0, 0], ![0, 2, 2, 0, 3]]

/-- A lower bound of the entry `(3, 4)` of a pair with the label `4` from a point with `f` far
points. -/
def traceFarLow (f : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 3].getD f 0

/-- The facts. -/
def traceLimits : Limits where
  enabled k i j := traceCode.cyc j i k
  low := traceLow
  high := traceHigh
  farLow := traceFarLow

/-- The possible lists of the entries `(3, 4)` of the pairs at the far atom from a point. -/
def traceHists : List (List ℕ) := [
  [2, 1, 1, 1, 1, 3, 3],
  [2, 2, 1, 1, 1, 2, 3],
  [2, 2, 1, 1, 2, 3, 3],
  [2, 2, 2, 1, 1, 3, 3],
  [2, 2, 2, 1, 2, 2, 3],
  [2, 1, 2, 1, 3, 2, 3],
  [2, 1, 1, 1, 3, 3, 3],
  [1, 1, 2, 2, 3, 2, 3],
  [2, 2, 2, 2, 2, 3, 3],
  [2, 1, 2, 2, 3, 3, 3],
  [2, 2, 2, 1, 1, 1, 3],
  [2, 2, 2, 1, 1, 2, 2],
  [3, 2, 2, 1, 1, 2, 3],
  [2, 2, 2, 2, 1, 2, 3],
  [3, 3, 2, 1, 2, 2, 3],
  [2, 2, 2, 2, 2, 2, 2],
  [2, 3, 2, 2, 2, 2, 3],
  [3, 3, 1, 2, 2, 2, 3],
  [2, 2, 2, 2, 2, 2, 3, 3],
  [2, 2, 2, 2, 2, 2, 2, 2],
  [3, 2, 2, 2, 2, 2, 2, 3],
  [2, 2, 2, 2, 3, 2, 2, 3],
  [3, 3, 2, 2, 2, 2, 3, 3],
  [2, 2, 2, 2, 3, 3, 3, 3],
  [3, 2, 3, 2, 2, 2, 3, 3],
  [2, 2, 3, 2, 3, 2, 3, 3],
  [2, 2, 3, 3, 2, 2, 3, 3],
  [3, 3, 3, 2, 2, 2, 2, 3],
  [2, 2, 2, 2, 2, 3, 3, 3, 3],
  [3, 3, 2, 2, 2, 2, 2, 3, 3],
  [3, 2, 2, 2, 2, 2, 3, 3, 3],
  [3, 3, 3, 2, 2, 2, 3, 3, 3],
  [2, 3, 3, 2, 2, 2, 2, 3, 3],
  [2, 2, 2, 3, 2, 3, 2, 3, 3],
  [3, 2, 3, 3, 2, 2, 3, 3, 3],
  [2, 3, 3, 3, 2, 2, 3, 3, 3],
  [3, 2, 2, 3, 2, 3, 3, 3, 3],
  [2, 2, 3, 3, 3, 2, 2, 2, 3],
  [3, 3, 3, 3, 2, 2, 2, 3, 3],
  [3, 3, 2, 3, 2, 3, 2, 3, 3],
  [3, 3, 3, 2, 3, 2, 2, 3, 3],
  [2, 3, 2, 3, 3, 3, 2, 3, 3],
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]]

end RACatalog.S4N0.RA2997
