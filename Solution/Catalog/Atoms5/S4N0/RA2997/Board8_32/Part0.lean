/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_32.Clauses

/-!
# The board 8_32 of $2997_{3013}$, part 0

The rows 0 to 23 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 23 of the refutation of the board 8_32. -/
def rows8_32_0 : List Row :=
  [.input 0 (.cover 8 13),
   .input 1 (.distinct 8 36 3 4),
   .input 2 (.distinct 8 37 3 4),
   .input 3 (.cover 12 13),
   .input 4 (.triangle 8 12 36 3 3 3),
   .input 5 (.triangle 8 12 36 3 3 4),
   .input 6 (.triangle 8 12 37 3 3 3),
   .input 7 (.triangle 8 12 37 3 3 4),
   .input 8 (.named 13 8 3 3 1),
   .input 9 (.named 13 8 3 4 1),
   .input 10 (.named 13 8 3 3 2),
   .input 11 (.named 13 8 3 4 2),
   .input 12 (.named 13 12 3 3 1),
   .input 13 (.named 13 12 3 3 2),
   .learned 14 0x2c22,
   .learned 15 0x3ca7,
   .learned 16 0x40a7,
   .learned 17 0xf0898d,
   .learned 18 0x81,
   .learned 19 0x1a1,
   .learned 20 0x1a2,
   .learned 21 0xc2,
   .learned 22 0xc2,
   .learned 23 0x5822]

/-- The rows 0 to 23 are correct. -/
theorem part8_32_0 :
    partOk Bounded2997.C board8_32 db8_32 13 5 rows8_32_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
