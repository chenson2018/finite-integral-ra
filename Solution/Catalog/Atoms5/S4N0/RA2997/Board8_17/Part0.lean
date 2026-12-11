/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_17.Clauses

/-!
# The board 8_17 of $2997_{3013}$, part 0

The rows 0 to 39 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 39 of the refutation of the board 8_17. -/
def rows8_17_0 : List Row :=
  [.input 0 (.cover 7 12),
   .input 1 (.distinct 7 34 3 4),
   .input 2 (.distinct 7 35 3 4),
   .input 3 (.cover 10 12),
   .input 4 (.distinct 10 34 3 4),
   .input 5 (.distinct 10 35 3 4),
   .input 6 (.cover 11 12),
   .input 7 (.cover 12 13),
   .input 8 (.triangle 7 11 34 3 4 3),
   .input 9 (.triangle 7 11 35 3 4 3),
   .input 10 (.triangle 7 13 34 3 4 3),
   .input 11 (.triangle 7 13 35 3 4 3),
   .input 12 (.triangle 10 13 34 3 4 3),
   .input 13 (.triangle 10 13 35 3 4 3),
   .input 14 (.named 12 7 3 3 1),
   .input 15 (.named 12 7 3 3 2),
   .input 16 (.named 12 10 3 3 1),
   .input 17 (.named 12 10 3 3 2),
   .input 18 (.named 12 11 3 4 1),
   .input 19 (.named 12 11 3 4 2),
   .input 20 (.named 12 13 3 4 1),
   .input 21 (.named 12 13 3 4 2),
   .input 22 (.witness 0 34 4 4 1),
   .input 23 (.witness 0 35 4 4 2),
   .learned 24 0x12146,
   .learned 25 0x1928b,
   .learned 26 0x1724a,
   .learned 27 0x14187,
   .learned 28 0x2417045,
   .learned 29 0x526c4545,
   .learned 30 0x541,
   .learned 31 0x181,
   .learned 32 0x7c1,
   .learned 33 0x642,
   .learned 34 0x603,
   .learned 35 0x201,
   .learned 36 0x3820c4,
   .learned 37 0x602,
   .learned 38 0x882,
   .learned 39 0xd042]

/-- The rows 0 to 39 are correct. -/
theorem part8_17_0 :
    partOk Bounded2997.C board8_17 db8_17 13 6 rows8_17_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
