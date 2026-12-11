/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_867.Clauses

/-!
# The board 10_867 of $2997_{3013}$, part 0

The rows 0 to 25 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 25 of the refutation of the board 10_867. -/
def rows10_867_0 : List Row :=
  [.input 0 (.cover 6 13),
   .input 1 (.cover 10 13),
   .input 2 (.distinct 10 32 3 4),
   .input 3 (.distinct 10 33 3 4),
   .input 4 (.triangle 6 10 32 3 3 3),
   .input 5 (.triangle 6 10 32 3 4 3),
   .input 6 (.triangle 6 10 33 3 3 3),
   .input 7 (.triangle 6 10 33 3 4 3),
   .input 8 (.named 13 6 3 3 1),
   .input 9 (.named 13 6 3 3 2),
   .input 10 (.named 13 10 3 3 1),
   .input 11 (.named 13 10 3 4 1),
   .input 12 (.named 13 10 3 3 2),
   .input 13 (.named 13 10 3 4 2),
   .learned 14 0x3444,
   .learned 15 0x3cc7,
   .learned 16 0x1611a9a4,
   .learned 17 0x142235e1,
   .learned 18 0x221,
   .learned 19 0x18443e21,
   .learned 20 0xc1,
   .learned 21 0x241,
   .learned 22 0x202,
   .learned 23 0x3045,
   .learned 24 0x122,
   .learned 25 0x5022]

/-- The rows 0 to 25 are correct. -/
theorem part10_867_0 :
    partOk Bounded2997.C board10_867 db10_867 13 5 rows10_867_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
