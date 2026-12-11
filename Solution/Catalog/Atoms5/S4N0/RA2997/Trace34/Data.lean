/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Traces

/-!
# The trace certificate of $2997_{3013}$ for 34 points

The certificate `cert34` and the order `order34` (`Solution.Theory.TraceCertificate`): the
possible profiles of the points, and the pairs of profiles whose pair checks are in the modules
`Trace34.Pair<i>`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace

/-- The trace certificate for 34 points. -/
def cert34 : Cert where
  norm := 3041
  localRows := [((-8990926), .size (8, 10, 10) 2), ((-10000000), .size (8, 10, 10) 4),
      ((-736592), .edge (8, 10, 10) 1 2 1), (1062928, .edge (8, 10, 10) 1 3 1), ((-570725), .edge
      (8, 10, 10) 1 3 2), (609224, .edge (8, 10, 10) 1 4 1), ((-304612), .edge (8, 10, 10) 1 4 2),
      (107845, .edge (8, 10, 10) 1 4 3), (1427056, .edge (8, 10, 10) 2 3 2), (913836, .edge
      (8, 10, 10) 2 4 2), ((-1255102), .edge (8, 10, 10) 3 4 4), ((-9495463), .size (9, 9, 10) 4),
      ((-358417), .edge (9, 9, 10) 1 2 1), (1131136, .edge (9, 9, 10) 1 3 1), ((-398763), .edge
      (9, 9, 10) 1 3 2), (333852, .edge (9, 9, 10) 1 4 1), ((-579984), .edge (9, 9, 10) 1 4 2),
      ((-608856), .edge (9, 9, 10) 1 4 4), ((-735644), .edge (9, 9, 10) 3 4 4), ((-3404603), .size
      (9, 10, 9) 1), ((-7737320), .size (9, 10, 9) 2), ((-9618396), .size (9, 10, 9) 4),
      ((-699440), .edge (9, 10, 9) 1 2 1), (313938, .edge (9, 10, 9) 1 2 2), (1206516, .edge
      (9, 10, 9) 1 3 1), ((-259447), .edge (9, 10, 9) 1 3 2), (642925, .edge (9, 10, 9) 1 4 1),
      ((-71653), .edge (9, 10, 9) 1 4 2), (1262244, .edge (9, 10, 9) 2 3 2), (761530, .edge
      (9, 10, 9) 2 4 2), ((-1250898), .edge (9, 10, 9) 3 4 4), ((-6097273), .size (10, 10, 8) 1),
      ((-4850756), .size (10, 10, 8) 4), ((-654693), .edge (10, 10, 8) 1 2 1), (1182276, .edge
      (10, 10, 8) 1 3 1), (609224, .edge (10, 10, 8) 1 4 1), ((-631199), .edge (10, 10, 8) 3 4 4)]
  traces := [(152306, ⟨1, 1, 2, 4, 2, 1, 1, 4⟩), ((-1788673), ⟨1, 1, 3, 3, 3, 1, 1, 3⟩),
      (153218, ⟨1, 1, 4, 4, 1, 4, 4, 1⟩), (649336, ⟨1, 2, 3, 3, 3, 1, 2, 3⟩),
      ((-565140), ⟨3, 3, 4, 4, 4, 3, 3, 4⟩)]
  far := lookup [] [((9, 10, 9), [(2, 1565927), (3, (-782963))]), ((10, 10, 8), [(2, 523282), (3,
      (-523282))])]
  bonus := lookup 0 []

/-- The order of 34 points. -/
def order34 : Order where
  lim := traceLimits
  cert := cert34
  U := 17
  n := 34
  profiles := [(8, 10, 10), (9, 9, 10), (9, 10, 9), (10, 8, 10), (10, 9, 9), (10, 10, 8)]
  hists := traceHists
  reps := [((8, 10, 10), (8, 10, 10)), ((8, 10, 10), (9, 9, 10)), ((8, 10, 10), (9, 10, 9)),
      ((8, 10, 10), (10, 8, 10)), ((8, 10, 10), (10, 9, 9)), ((8, 10, 10), (10, 10, 8)),
      ((9, 9, 10), (9, 9, 10)), ((9, 9, 10), (9, 10, 9)), ((9, 9, 10), (10, 10, 8)), ((9, 10, 9),
      (9, 10, 9)), ((9, 10, 9), (10, 9, 9)), ((9, 10, 9), (10, 10, 8)), ((10, 10, 8), (10, 10, 8))]

/-- The checks of the order other than the pairs. -/
theorem check34 : order34.check = true := by decide +kernel

end RACatalog.S4N0.RA2997
