/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_2.Clauses

/-!
# The board 6_2 of $2997_{3013}$, part 0

The rows 0 to 19 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 19 of the refutation of the board 6_2. -/
def rows6_2_0 : List Row :=
  [.input 0 (.cover 7 11),
   .input 1 (.distinct 7 11 1 2),
   .input 2 (.distinct 7 30 3 4),
   .input 3 (.distinct 7 31 3 4),
   .input 4 (.triangle 7 10 30 3 4 3),
   .input 5 (.triangle 7 10 31 3 4 3),
   .input 6 (.named 11 7 3 3 1),
   .input 7 (.named 11 7 3 3 2),
   .input 8 (.named 11 10 3 4 2),
   .input 9 (.witness 0 11 4 2 4),
   .input 10 (.witness 0 30 4 4 1),
   .input 11 (.witness 0 31 4 4 2),
   .learned 12 0x764a32b,
   .learned 13 0x28a,
   .learned 14 0xa821,
   .learned 15 0xf1,
   .learned 16 0x913,
   .learned 17 0xf1,
   .learned 18 0xe2,
   .learned 19 0x912]

/-- The rows 0 to 19 are correct. -/
theorem part6_2_0 :
    partOk Bounded2997.C board6_2 db6_2 12 4 rows6_2_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
