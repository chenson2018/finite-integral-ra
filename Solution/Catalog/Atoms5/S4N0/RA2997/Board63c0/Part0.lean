/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board63c0.Clauses

/-!
# The board 63c0 of $2997_{3013}$, part 0

The rows 0 to 0 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 0 of the refutation of the board 63c0. -/
def rows63c0_0 : List Row :=
  [.input 0 (.witness 0 10 1 4 4)]

/-- The rows 0 to 0 are correct. -/
theorem part63c0_0 :
    partOk Bounded2997.C board63c0 db63c0 1 1 rows63c0_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
