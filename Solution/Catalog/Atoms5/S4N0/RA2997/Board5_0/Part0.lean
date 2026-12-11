/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board5_0.Clauses

/-!
# The board 5_0 of $2997_{3013}$, part 0

The rows 0 to 23 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 23 of the refutation of the board 5_0. -/
def rows5_0_0 : List Row :=
  [.input 0 (.cover 0 28),
   .input 1 (.cover 9 10),
   .input 2 (.distinct 9 27 3 4),
   .input 3 (.distinct 9 28 3 4),
   .input 4 (.distinct 9 29 3 4),
   .input 5 (.triangle 6 9 27 3 3 4),
   .input 6 (.triangle 6 9 28 3 3 4),
   .input 7 (.triangle 6 9 29 3 3 4),
   .input 8 (.named 10 9 3 3 1),
   .input 9 (.named 10 9 3 3 2),
   .input 10 (.witness 0 28 4 4 1),
   .input 11 (.witness 0 28 4 4 2),
   .input 12 (.witness 0 27 4 4 1),
   .input 13 (.witness 0 29 4 4 2),
   .learned 14 0x34a6,
   .learned 15 0xd4d,
   .learned 16 0x194d,
   .learned 17 0x114d,
   .learned 18 0x1023,
   .learned 19 0x201,
   .learned 20 0x1c2,
   .learned 21 0xa3,
   .learned 22 0x2c43,
   .learned 23 0x5c22]

/-- The rows 0 to 23 are correct. -/
theorem part5_0_0 :
    partOk Bounded2997.C board5_0 db5_0 12 5 rows5_0_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
