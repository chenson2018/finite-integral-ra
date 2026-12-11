/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board4_4.Clauses

/-!
# The board 4_4 of $2997_{3013}$, part 0

The rows 0 to 30 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 30 of the refutation of the board 4_4. -/
def rows4_4_0 : List Row :=
  [.input 0 (.cover 0 23),
   .input 1 (.cover 0 24),
   .input 2 (.cover 8 9),
   .input 3 (.distinct 8 22 3 4),
   .input 4 (.distinct 8 23 3 4),
   .input 5 (.distinct 8 24 3 4),
   .input 6 (.distinct 8 25 3 4),
   .input 7 (.triangle 6 8 22 3 3 4),
   .input 8 (.triangle 6 8 23 3 3 4),
   .input 9 (.triangle 6 8 24 3 3 4),
   .input 10 (.triangle 6 8 25 3 3 4),
   .input 11 (.named 9 8 3 3 1),
   .input 12 (.named 9 8 3 3 2),
   .input 13 (.witness 0 23 4 4 1),
   .input 14 (.witness 0 23 4 4 2),
   .input 15 (.witness 0 24 4 4 1),
   .input 16 (.witness 0 24 4 4 2),
   .input 17 (.witness 0 22 4 4 1),
   .input 18 (.witness 0 25 4 4 2),
   .learned 19 0x44e8,
   .learned 20 0xdb1,
   .learned 21 0x1db1,
   .learned 22 0x1db1,
   .learned 23 0x15b1,
   .learned 24 0x1858e14,
   .learned 25 0x30445,
   .learned 26 0x2a1,
   .learned 27 0x242,
   .learned 28 0xc3,
   .learned 29 0x3443,
   .learned 30 0x7422]

/-- The rows 0 to 30 are correct. -/
theorem part4_4_0 :
    partOk Bounded2997.C board4_4 db4_4 12 5 rows4_4_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
