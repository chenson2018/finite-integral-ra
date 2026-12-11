/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_16.Clauses

/-!
# The board 6_16 of $2997_{3013}$, part 0

The rows 0 to 24 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 24 of the refutation of the board 6_16. -/
def rows6_16_0 : List Row :=
  [.input 0 (.cover 0 21),
   .input 1 (.cover 8 9),
   .input 2 (.distinct 8 20 3 4),
   .input 3 (.distinct 8 21 3 4),
   .input 4 (.distinct 8 22 3 4),
   .input 5 (.triangle 8 10 20 3 4 3),
   .input 6 (.triangle 8 10 21 3 4 3),
   .input 7 (.triangle 8 10 22 3 4 3),
   .input 8 (.triangle 8 11 20 3 4 3),
   .input 9 (.triangle 8 11 21 3 4 3),
   .input 10 (.triangle 8 11 22 3 4 3),
   .input 11 (.named 9 8 3 3 1),
   .input 12 (.named 9 8 3 3 2),
   .input 13 (.witness 0 20 4 4 1),
   .input 14 (.witness 0 21 4 4 1),
   .input 15 (.witness 0 21 4 4 2),
   .input 16 (.witness 0 22 4 4 2),
   .learned 17 0xd0e,
   .learned 18 0x90e,
   .learned 19 0x32dd1,
   .learned 20 0x9a121,
   .learned 21 0x2a6231f2,
   .learned 22 0x41,
   .learned 23 0x201,
   .learned 24 0x1822]

/-- The rows 0 to 24 are correct. -/
theorem part6_16_0 :
    partOk Bounded2997.C board6_16 db6_16 12 5 rows6_16_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
