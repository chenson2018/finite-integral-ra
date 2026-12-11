/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_781.Clauses

/-!
# The board 10_781 of $2997_{3013}$, part 0

The rows 0 to 22 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 22 of the refutation of the board 10_781. -/
def rows10_781_0 : List Row :=
  [.input 0 (.cover 8 13),
   .input 1 (.distinct 8 34 3 4),
   .input 2 (.distinct 8 35 3 4),
   .input 3 (.cover 13 15),
   .input 4 (.triangle 8 15 34 3 3 3),
   .input 5 (.triangle 8 15 34 3 3 4),
   .input 6 (.triangle 8 15 35 3 3 3),
   .input 7 (.triangle 8 15 35 3 3 4),
   .input 8 (.named 13 8 3 3 1),
   .input 9 (.named 13 8 3 4 1),
   .input 10 (.named 13 8 3 3 2),
   .input 11 (.named 13 8 3 4 2),
   .input 12 (.named 13 15 3 3 1),
   .input 13 (.named 13 15 3 3 2),
   .learned 14 0x3886,
   .learned 15 0x3c86,
   .learned 16 0xe0896c,
   .learned 17 0x710a1,
   .learned 18 0x181,
   .learned 19 0x182,
   .learned 20 0xc2,
   .learned 21 0xc2,
   .learned 22 0x5422]

/-- The rows 0 to 22 are correct. -/
theorem part10_781_0 :
    partOk Bounded2997.C board10_781 db10_781 13 5 rows10_781_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
