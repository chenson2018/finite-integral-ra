/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_44.Clauses

/-!
# The board 8_44 of $2997_{3013}$, part 0

The rows 0 to 23 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 23 of the refutation of the board 8_44. -/
def rows8_44_0 : List Row :=
  [.input 0 (.cover 7 13),
   .input 1 (.distinct 7 36 3 4),
   .input 2 (.distinct 7 37 3 4),
   .input 3 (.cover 11 13),
   .input 4 (.triangle 7 11 36 3 3 3),
   .input 5 (.triangle 7 11 36 3 3 4),
   .input 6 (.triangle 7 11 37 3 3 3),
   .input 7 (.triangle 7 11 37 3 3 4),
   .input 8 (.named 13 7 3 3 1),
   .input 9 (.named 13 7 3 4 1),
   .input 10 (.named 13 7 3 3 2),
   .input 11 (.named 13 7 3 4 2),
   .input 12 (.named 13 11 3 3 1),
   .input 13 (.named 13 11 3 3 2),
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
theorem part8_44_0 :
    partOk Bounded2997.C board8_44 db8_44 13 5 rows8_44_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
