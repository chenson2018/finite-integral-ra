/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_864.Clauses

/-!
# The board 10_864 of $2997_{3013}$, part 0

The rows 0 to 80 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 80 of the refutation of the board 10_864. -/
def rows10_864_0 : List Row :=
  [.input 0 (.cover 9 14),
   .input 1 (.cover 10 13),
   .input 2 (.cover 13 14),
   .input 3 (.cover 13 15),
   .input 4 (.cover 14 15),
   .input 5 (.cover 14 34),
   .input 6 (.cover 14 35),
   .input 7 (.distinct 14 38 1 4),
   .input 8 (.cover 15 36),
   .input 9 (.cover 15 37),
   .input 10 (.triangle 0 34 37 1 0 2),
   .input 11 (.triangle 0 35 36 2 0 1),
   .input 12 (.triangle 0 35 38 2 0 1),
   .input 13 (.triangle 9 15 36 3 3 3),
   .input 14 (.triangle 9 15 36 3 4 3),
   .input 15 (.triangle 9 15 37 3 3 3),
   .input 16 (.triangle 9 15 37 3 4 3),
   .input 17 (.triangle 10 14 34 3 3 4),
   .input 18 (.triangle 10 14 35 3 3 4),
   .input 19 (.triangle 10 15 34 3 3 4),
   .input 20 (.triangle 10 15 35 3 3 4),
   .input 21 (.triangle 14 34 36 1 0 3),
   .input 22 (.triangle 14 34 36 2 0 3),
   .input 23 (.triangle 14 34 36 4 0 3),
   .input 24 (.triangle 14 35 37 1 0 3),
   .input 25 (.triangle 14 35 37 2 0 3),
   .input 26 (.triangle 14 35 37 4 0 3),
   .input 27 (.triangle 14 35 39 3 0 1),
   .input 28 (.triangle 14 35 39 3 0 4),
   .input 29 (.triangle 15 34 36 3 0 1),
   .input 30 (.triangle 15 34 36 3 0 2),
   .input 31 (.triangle 15 34 36 3 0 4),
   .input 32 (.triangle 15 35 37 3 0 1),
   .input 33 (.triangle 15 35 37 3 0 2),
   .input 34 (.triangle 15 35 37 3 0 4),
   .input 35 (.named 13 10 3 4 1),
   .input 36 (.named 13 10 3 4 2),
   .input 37 (.named 13 14 3 3 1),
   .input 38 (.named 13 14 3 3 2),
   .input 39 (.named 13 15 3 3 1),
   .input 40 (.named 13 15 3 3 2),
   .input 41 (.named 13 36 3 0 3),
   .input 42 (.named 13 37 3 0 3),
   .input 43 (.named 14 9 3 3 1),
   .input 44 (.named 14 9 3 3 2),
   .input 45 (.named 14 13 3 3 1),
   .input 46 (.named 14 13 3 3 2),
   .input 47 (.named 14 15 3 4 1),
   .input 48 (.named 14 15 3 4 2),
   .input 49 (.named 14 34 3 0 3),
   .input 50 (.named 15 14 3 1 1),
   .input 51 (.named 15 14 3 4 1),
   .input 52 (.named 15 14 3 1 2),
   .input 53 (.named 15 14 3 4 2),
   .input 54 (.named 15 35 3 0 3),
   .learned 55 0x72c,
   .learned 56 0x72e,
   .learned 57 0x42f,
   .learned 58 0x22e,
   .learned 59 0xe468e,
   .learned 60 0xecc19,
   .learned 61 0x70993a8,
   .learned 62 0xecb17,
   .learned 63 0xfc99462c07b63a78f95085812e06ada35,
   .learned 64 0x40285593122dcf1f405829706bde0402b1ab6,
   .learned 65 0x181,
   .learned 66 0x1781,
   .learned 67 0x381,
   .learned 68 0x1901,
   .learned 69 0x867d001,
   .learned 70 0x540bc,
   .learned 71 0xa8086,
   .learned 72 0xa8107,
   .learned 73 0xa8188,
   .learned 74 0x8404103,
   .learned 75 0x1f01,
   .learned 76 0x9070e83,
   .learned 77 0x1e81,
   .learned 78 0x8c083,
   .learned 79 0x8c104,
   .learned 80 0x140082]

/-- The rows 0 to 80 are correct. -/
theorem part10_864_0 :
    partOk Bounded2997.C board10_864 db10_864 14 7 rows10_864_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
