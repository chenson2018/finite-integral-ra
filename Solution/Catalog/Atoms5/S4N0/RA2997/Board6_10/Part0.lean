/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_10.Clauses

/-!
# The board 6_10 of $2997_{3013}$, part 0

The rows 0 to 25 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 25 of the refutation of the board 6_10. -/
def rows6_10_0 : List Row :=
  [.input 0 (.cover 0 27),
   .input 1 (.cover 6 10),
   .input 2 (.distinct 6 26 3 4),
   .input 3 (.distinct 6 27 3 4),
   .input 4 (.distinct 6 28 3 4),
   .input 5 (.triangle 6 9 26 3 4 3),
   .input 6 (.triangle 6 9 27 3 4 3),
   .input 7 (.triangle 6 9 28 3 4 3),
   .input 8 (.triangle 6 11 26 3 4 3),
   .input 9 (.triangle 6 11 27 3 4 3),
   .input 10 (.triangle 6 11 28 3 4 3),
   .input 11 (.named 10 6 3 3 1),
   .input 12 (.named 10 6 3 3 2),
   .input 13 (.witness 0 26 4 4 1),
   .input 14 (.witness 0 27 4 4 1),
   .input 15 (.witness 0 27 4 4 2),
   .input 16 (.witness 0 28 4 4 2),
   .learned 17 0x40a6,
   .learned 18 0x4864,
   .learned 19 0x32dd1,
   .learned 20 0x229b0,
   .learned 21 0x1022,
   .learned 22 0x261,
   .learned 23 0x222,
   .learned 24 0x1e3,
   .learned 25 0x38443]

/-- The rows 0 to 25 are correct. -/
theorem part6_10_0 :
    partOk Bounded2997.C board6_10 db6_10 12 5 rows6_10_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
