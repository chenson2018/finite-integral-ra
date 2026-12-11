/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Traces

/-!
# The trace certificate of $2997_{3013}$ for 32 points

The certificate `cert32` and the order `order32` (`Solution.Theory.TraceCertificate`): the
possible profiles of the points, and the pairs of profiles whose pair checks are in the modules
`Trace32.Pair<i>`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace

/-- The trace certificate for 32 points. -/
def cert32 : Cert where
  norm := 7895
  localRows := [((-4661148), .size (8, 8, 10) 4), (800924, .edge (8, 8, 10) 1 3 1),
      ((-709493), .edge (8, 8, 10) 2 4 1), ((-189306), .edge (8, 8, 10) 3 4 4), ((-726057), .size
      (8, 9, 9) 2), ((-10000000), .size (8, 9, 9) 4), (675150, .edge (8, 9, 9) 1 3 1),
      ((-759139), .edge (8, 9, 9) 1 4 2), (841636, .edge (8, 9, 9) 2 3 2), ((-798037), .edge
      (8, 9, 9) 2 4 1), ((-394503), .edge (8, 9, 9) 3 4 4), ((-3915088), .size (8, 10, 8) 2),
      ((-7431612), .size (8, 10, 8) 4), ((-151673), .edge (8, 10, 8) 1 2 1), (725079, .edge
      (8, 10, 8) 1 3 1), (61300, .edge (8, 10, 8) 1 4 1), ((-687368), .edge (8, 10, 8) 1 4 2),
      (42699, .edge (8, 10, 8) 1 4 4), (794912, .edge (8, 10, 8) 2 3 2), ((-409785), .edge
      (8, 10, 8) 2 4 1), (338883, .edge (8, 10, 8) 2 4 2), (318230, .edge (8, 10, 8) 2 4 4),
      ((-358586), .edge (8, 10, 8) 3 4 4), ((-689177), .size (9, 9, 8) 1), ((-5387412), .size
      (9, 9, 8) 4), (76863, .edge (9, 9, 8) 1 2 2), (760324, .edge (9, 9, 8) 2 3 2),
      ((-751768), .edge (9, 9, 8) 2 4 1), ((-184839), .edge (9, 9, 8) 3 4 4), ((-4749567), .size
      (9, 10, 7) 1), ((-5800996), .size (9, 10, 7) 2), ((-157808), .edge (9, 10, 7) 1 2 1),
      (80636, .edge (9, 10, 7) 1 2 2), (705526, .edge (9, 10, 7) 1 3 1), (716293, .edge
      (9, 10, 7) 1 4 1), (697692, .edge (9, 10, 7) 1 4 4), (760324, .edge (9, 10, 7) 2 3 2),
      (720445, .edge (9, 10, 7) 2 4 2), (700147, .edge (9, 10, 7) 2 4 4), ((-360283), .edge
      (9, 10, 7) 3 4 4)]
  traces := [(137766, ⟨1, 1, 2, 3, 2, 1, 1, 3⟩), ((-908942), ⟨1, 1, 3, 3, 3, 1, 1, 3⟩),
      (167686, ⟨1, 1, 3, 4, 3, 1, 1, 4⟩), (41511, ⟨1, 1, 4, 4, 1, 4, 4, 1⟩),
      (173918, ⟨1, 2, 3, 3, 3, 1, 2, 3⟩), ((-284075), ⟨1, 3, 3, 4, 4, 1, 3, 3⟩),
      ((-284904), ⟨3, 3, 4, 4, 4, 3, 3, 4⟩)]
  far := lookup [] [((8, 9, 9), [(2, 2292886), (3, (-1146443))]), ((8, 10, 8), [(2, 1764683), (3,
      (-1764683))]), ((9, 9, 8), [(2, 940044), (3, (-940044))]), ((9, 10, 7), [(1, 2787225),
      (2, 1030967), (3, (-1960042))])]
  bonus := lookup 0 []

/-- The order of 32 points. -/
def order32 : Order where
  lim := traceLimits
  cert := cert32
  U := 56
  n := 32
  profiles := [(8, 8, 10), (8, 9, 9), (8, 10, 8), (9, 8, 9), (9, 9, 8), (9, 10, 7), (10, 8, 8),
      (10, 9, 7)]
  hists := traceHists
  reps := [((8, 8, 10), (8, 8, 10)), ((8, 8, 10), (8, 9, 9)), ((8, 8, 10), (8, 10, 8)),
      ((8, 8, 10), (9, 9, 8)), ((8, 8, 10), (9, 10, 7)), ((8, 9, 9), (8, 9, 9)), ((8, 9, 9),
      (8, 10, 8)), ((8, 9, 9), (9, 8, 9)), ((8, 9, 9), (9, 9, 8)), ((8, 9, 9), (9, 10, 7)),
      ((8, 9, 9), (10, 8, 8)), ((8, 9, 9), (10, 9, 7)), ((8, 10, 8), (8, 10, 8)), ((8, 10, 8),
      (9, 9, 8)), ((8, 10, 8), (9, 10, 7)), ((8, 10, 8), (10, 8, 8)), ((8, 10, 8), (10, 9, 7)),
      ((9, 9, 8), (9, 9, 8)), ((9, 9, 8), (9, 10, 7)), ((9, 10, 7), (9, 10, 7)), ((9, 10, 7),
      (10, 9, 7))]

/-- The checks of the order other than the pairs. -/
theorem check32 : order32.check = true := by decide +kernel

end RACatalog.S4N0.RA2997
