/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_4.Clauses

/-!
# The board 6_4 of $2997_{3013}$, part 0

The rows 0 to 14 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 14 of the refutation of the board 6_4. -/
def rows6_4_0 : List Row :=
  [.input 0 (.cover 9 10),
   .input 1 (.distinct 9 26 3 4),
   .input 2 (.distinct 9 27 3 4),
   .input 3 (.triangle 9 11 26 3 4 3),
   .input 4 (.triangle 9 11 27 3 4 3),
   .input 5 (.named 10 9 3 3 1),
   .input 6 (.named 10 9 3 3 2),
   .input 7 (.witness 0 26 4 4 1),
   .input 8 (.witness 0 27 4 4 2),
   .learned 9 0x934,
   .learned 10 0x379,
   .learned 11 0x21,
   .learned 12 0xa1,
   .learned 13 0x92,
   .learned 14 0x612]

/-- The rows 0 to 14 are correct. -/
theorem part6_4_0 :
    partOk Bounded2997.C board6_4 db6_4 12 4 rows6_4_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
