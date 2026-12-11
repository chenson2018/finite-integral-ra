/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_904.Clauses

/-!
# The board 10_904 of $2997_{3013}$, part 0

The rows 0 to 22 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 22 of the refutation of the board 10_904. -/
def rows10_904_0 : List Row :=
  [.input 0 (.cover 7 10),
   .input 1 (.cover 7 14),
   .input 2 (.distinct 10 19 3 4),
   .input 3 (.distinct 10 20 3 4),
   .input 4 (.triangle 10 14 19 3 3 3),
   .input 5 (.triangle 10 14 19 3 3 4),
   .input 6 (.triangle 10 14 20 3 3 3),
   .input 7 (.triangle 10 14 20 3 3 4),
   .input 8 (.named 7 10 3 3 1),
   .input 9 (.named 7 10 3 4 1),
   .input 10 (.named 7 10 3 3 2),
   .input 11 (.named 7 10 3 4 2),
   .input 12 (.named 7 14 3 3 1),
   .input 13 (.named 7 14 3 3 2),
   .learned 14 0x3886,
   .learned 15 0x3c86,
   .learned 16 0xe0892a,
   .learned 17 0x810a1,
   .learned 18 0x1c1,
   .learned 19 0x1c2,
   .learned 20 0xc2,
   .learned 21 0xc2,
   .learned 22 0x4c22]

/-- The rows 0 to 22 are correct. -/
theorem part10_904_0 :
    partOk Bounded2997.C board10_904 db10_904 13 5 rows10_904_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
