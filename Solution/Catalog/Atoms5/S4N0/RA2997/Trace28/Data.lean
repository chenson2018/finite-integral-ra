/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Traces

/-!
# The trace certificate of $2997_{3013}$ for 28 points

The certificate `cert28` and the order `order28` (`Solution.Theory.TraceCertificate`): the
possible profiles of the points, and the pairs of profiles whose pair checks are in the modules
`Trace28.Pair<i>`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace

/-- The trace certificate for 28 points. -/
def cert28 : Cert where
  norm := 3623
  localRows := [((-499117), .size (7, 7, 8) 4), ((-103867), .edge (7, 7, 8) 1 4 2),
      ((-13253), .edge (7, 7, 8) 1 4 4), ((-99005), .edge (7, 7, 8) 2 3 1), ((-103826), .edge
      (7, 7, 8) 3 4 4), ((-359096), .size (7, 8, 7) 2), ((-827027), .size (7, 8, 7) 4),
      ((-83188), .edge (7, 8, 7) 1 2 1), ((-49584), .edge (7, 8, 7) 1 3 2), ((-34498), .edge
      (7, 8, 7) 1 4 2), (6837, .edge (7, 8, 7) 1 4 4), (44708, .edge (7, 8, 7) 2 3 2),
      ((-149870), .edge (7, 8, 7) 2 3 3), (42834, .edge (7, 8, 7) 2 4 2), ((-196082), .edge
      (7, 8, 7) 3 4 4)]
  traces := [((-15022), ⟨1, 1, 2, 2, 2, 1, 1, 2⟩), (14664, ⟨1, 1, 2, 4, 2, 1, 1, 4⟩),
      ((-93157), ⟨1, 1, 3, 3, 3, 1, 1, 3⟩), (90786, ⟨1, 1, 3, 4, 1, 3, 4, 1⟩),
      (37850, ⟨1, 2, 3, 4, 4, 1, 2, 3⟩), ((-31318), ⟨1, 2, 4, 4, 4, 1, 2, 4⟩),
      ((-74421), ⟨1, 3, 3, 4, 3, 3, 4, 1⟩), (54346, ⟨1, 3, 4, 4, 4, 1, 3, 4⟩)]
  far := lookup [] [((7, 7, 8), [(2, 236814), (3, (-236814))]), ((7, 8, 7), [(1, 1000000),
      (2, 361529), (3, (-694863))])]
  bonus := lookup 0 []

/-- The order of 28 points. -/
def order28 : Order where
  lim := traceLimits
  cert := cert28
  U := 28
  n := 28
  profiles := [(7, 7, 8), (7, 8, 7), (8, 7, 7)]
  hists := traceHists
  reps := [((7, 7, 8), (7, 7, 8)), ((7, 7, 8), (7, 8, 7)), ((7, 8, 7), (7, 8, 7)), ((7, 8, 7),
      (8, 7, 7))]

/-- The checks of the order other than the pairs. -/
theorem check28 : order28.check = true := by decide +kernel

end RACatalog.S4N0.RA2997
