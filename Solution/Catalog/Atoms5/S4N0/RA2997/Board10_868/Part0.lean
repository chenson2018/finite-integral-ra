/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_868.Clauses

/-!
# The board 10_868 of $2997_{3013}$, part 0

The rows 0 to 25 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 25 of the refutation of the board 10_868. -/
def rows10_868_0 : List Row :=
  [.input 0 (.cover 7 10),
   .input 1 (.cover 10 13),
   .input 2 (.distinct 13 26 3 4),
   .input 3 (.distinct 13 27 3 4),
   .input 4 (.triangle 7 13 26 3 3 3),
   .input 5 (.triangle 7 13 26 3 4 3),
   .input 6 (.triangle 7 13 27 3 3 3),
   .input 7 (.triangle 7 13 27 3 4 3),
   .input 8 (.named 10 7 3 3 1),
   .input 9 (.named 10 7 3 3 2),
   .input 10 (.named 10 13 3 3 1),
   .input 11 (.named 10 13 3 4 1),
   .input 12 (.named 10 13 3 3 2),
   .input 13 (.named 10 13 3 4 2),
   .learned 14 0x38a6,
   .learned 15 0x90954d,
   .learned 16 0x182325a5,
   .learned 17 0x22,
   .learned 18 0x221,
   .learned 19 0x207339e1,
   .learned 20 0xc1,
   .learned 21 0x1e1,
   .learned 22 0x1e2,
   .learned 23 0x2c45,
   .learned 24 0x2c46,
   .learned 25 0x5c22]

/-- The rows 0 to 25 are correct. -/
theorem part10_868_0 :
    partOk Bounded2997.C board10_868 db10_868 13 5 rows10_868_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
