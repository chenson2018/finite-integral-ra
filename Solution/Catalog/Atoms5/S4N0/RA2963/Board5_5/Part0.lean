/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2963.Board5_5.Clauses

/-!
# The board 5_5 of $2963_{3013}$, part 0

The rows 0 to 0 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 0 of the refutation of the board 5_5. -/
def rows5_5_0 : List Row :=
  [.input 0 (.witness 0 6 4 4 4)]

/-- The rows 0 to 0 are correct. -/
theorem part5_5_0 :
    partOk Bounded2963.C board5_5 db5_5 1 1 rows5_5_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2963
