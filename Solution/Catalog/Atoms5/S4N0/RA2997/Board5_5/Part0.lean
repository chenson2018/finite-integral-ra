/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board5_5.Clauses

/-!
# The board 5_5 of $2997_{3013}$, part 0

The rows 0 to 25 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 25 of the refutation of the board 5_5. -/
def rows5_5_0 : List Row :=
  [.input 0 (.distinct 6 7 1 2),
   .input 1 (.distinct 6 10 1 2),
   .input 2 (.distinct 7 8 1 2),
   .input 3 (.distinct 8 9 1 2),
   .input 4 (.distinct 9 10 1 2),
   .input 5 (.witness 0 6 4 1 4),
   .input 6 (.witness 0 6 4 2 4),
   .input 7 (.witness 0 8 4 1 4),
   .input 8 (.witness 0 8 4 2 4),
   .input 9 (.witness 0 9 4 1 4),
   .input 10 (.witness 0 9 4 2 4),
   .input 11 (.witness 0 10 4 1 4),
   .input 12 (.witness 0 10 4 2 4),
   .input 13 (.witness 0 7 4 1 4),
   .input 14 (.witness 0 7 4 2 4),
   .learned 15 0x17b54873065,
   .learned 16 0x181,
   .learned 17 0x101,
   .learned 18 0xe2,
   .learned 19 0x241,
   .learned 20 0x223,
   .learned 21 0x1e2,
   .learned 22 0x1c2,
   .learned 23 0x2e2,
   .learned 24 0x2c2,
   .learned 25 0x3022]

/-- The rows 0 to 25 are correct. -/
theorem part5_5_0 :
    partOk Bounded2997.C board5_5 db5_5 12 5 rows5_5_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
