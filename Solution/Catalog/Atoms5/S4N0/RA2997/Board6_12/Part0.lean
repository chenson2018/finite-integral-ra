/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_12.Clauses

/-!
# The board 6_12 of $2997_{3013}$, part 0

The rows 0 to 26 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 26 of the refutation of the board 6_12. -/
def rows6_12_0 : List Row :=
  [.input 0 (.cover 0 26),
   .input 1 (.cover 6 10),
   .input 2 (.distinct 6 25 3 4),
   .input 3 (.distinct 6 26 3 4),
   .input 4 (.distinct 6 27 3 4),
   .input 5 (.triangle 6 9 25 3 4 3),
   .input 6 (.triangle 6 9 26 3 4 3),
   .input 7 (.triangle 6 9 27 3 4 3),
   .input 8 (.triangle 6 11 25 3 4 3),
   .input 9 (.triangle 6 11 26 3 4 3),
   .input 10 (.triangle 6 11 27 3 4 3),
   .input 11 (.named 10 6 3 3 1),
   .input 12 (.named 10 6 3 3 2),
   .input 13 (.witness 0 25 4 4 1),
   .input 14 (.witness 0 26 4 4 1),
   .input 15 (.witness 0 26 4 4 2),
   .input 16 (.witness 0 27 4 4 2),
   .learned 17 0x4ed,
   .learned 18 0x44c7,
   .learned 19 0x4c85,
   .learned 20 0x3b1f2,
   .learned 21 0x8e,
   .learned 22 0x1022,
   .learned 23 0x281,
   .learned 24 0x242,
   .learned 25 0x203,
   .learned 26 0x38443]

/-- The rows 0 to 26 are correct. -/
theorem part6_12_0 :
    partOk Bounded2997.C board6_12 db6_12 12 5 rows6_12_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
