/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board5_4.Clauses

/-!
# The board 5_4 of $2997_{3013}$, part 0

The rows 0 to 35 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 35 of the refutation of the board 5_4. -/
def rows5_4_0 : List Row :=
  [.input 0 (.cover 0 22),
   .input 1 (.cover 0 23),
   .input 2 (.cover 6 9),
   .input 3 (.distinct 6 21 3 4),
   .input 4 (.distinct 6 22 3 4),
   .input 5 (.distinct 6 23 3 4),
   .input 6 (.distinct 6 24 3 4),
   .input 7 (.triangle 6 8 21 3 4 3),
   .input 8 (.triangle 6 8 22 3 4 3),
   .input 9 (.triangle 6 8 23 3 4 3),
   .input 10 (.triangle 6 8 24 3 4 3),
   .input 11 (.triangle 6 10 21 3 4 3),
   .input 12 (.triangle 6 10 22 3 4 3),
   .input 13 (.triangle 6 10 23 3 4 3),
   .input 14 (.triangle 6 10 24 3 4 3),
   .input 15 (.named 9 6 3 3 1),
   .input 16 (.named 9 6 3 3 2),
   .input 17 (.witness 0 21 4 4 1),
   .input 18 (.witness 0 22 4 4 1),
   .input 19 (.witness 0 22 4 4 2),
   .input 20 (.witness 0 23 4 4 1),
   .input 21 (.witness 0 23 4 4 2),
   .input 22 (.witness 0 24 4 4 2),
   .learned 23 0x10b3d3,
   .learned 24 0x10b3d3,
   .learned 25 0x20e496,
   .learned 26 0x60a2c1,
   .learned 27 0x6860ce496,
   .learned 28 0x18e496,
   .learned 29 0x3042,
   .learned 30 0x681,
   .learned 31 0x5c2,
   .learned 32 0x503,
   .learned 33 0x284,
   .learned 34 0x4020c4,
   .learned 35 0x23042]

/-- The rows 0 to 35 are correct. -/
theorem part5_4_0 :
    partOk Bounded2997.C board5_4 db5_4 12 6 rows5_4_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
