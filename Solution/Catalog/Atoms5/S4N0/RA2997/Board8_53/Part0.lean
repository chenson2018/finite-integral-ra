/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board8_53.Clauses

/-!
# The board 8_53 of $2997_{3013}$, part 0

The rows 0 to 23 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 23 of the refutation of the board 8_53. -/
def rows8_53_0 : List Row :=
  [.input 0 (.cover 6 12),
   .input 1 (.cover 11 12),
   .input 2 (.distinct 11 34 3 4),
   .input 3 (.distinct 11 35 3 4),
   .input 4 (.triangle 6 11 34 3 3 3),
   .input 5 (.triangle 6 11 34 3 4 3),
   .input 6 (.triangle 6 11 35 3 3 3),
   .input 7 (.triangle 6 11 35 3 4 3),
   .input 8 (.named 12 6 3 3 1),
   .input 9 (.named 12 6 3 3 2),
   .input 10 (.named 12 11 3 3 1),
   .input 11 (.named 12 11 3 4 1),
   .input 12 (.named 12 11 3 3 2),
   .input 13 (.named 12 11 3 4 2),
   .learned 14 0x3444,
   .learned 15 0x3844,
   .learned 16 0x40e8,
   .learned 17 0xb08d8f,
   .learned 18 0x61,
   .learned 19 0x201,
   .learned 20 0x1a2,
   .learned 21 0xe2,
   .learned 22 0xc2,
   .learned 23 0x4c22]

/-- The rows 0 to 23 are correct. -/
theorem part8_53_0 :
    partOk Bounded2997.C board8_53 db8_53 13 5 rows8_53_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
