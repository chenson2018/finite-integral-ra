/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board10_688.Clauses

/-!
# The board 10_688 of $2997_{3013}$, part 0

The rows 0 to 70 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 70 of the refutation of the board 10_688. -/
def rows10_688_0 : List Row :=
  [.input 0 (.cover 6 7),
   .input 1 (.cover 6 14),
   .input 2 (.cover 6 15),
   .input 3 (.cover 10 15),
   .input 4 (.cover 10 16),
   .input 5 (.cover 13 15),
   .input 6 (.cover 14 37),
   .input 7 (.cover 15 16),
   .input 8 (.cover 15 17),
   .input 9 (.triangle 0 16 37 1 0 2),
   .input 10 (.triangle 0 17 36 2 0 1),
   .input 11 (.triangle 6 13 36 3 4 3),
   .input 12 (.triangle 6 13 37 3 4 3),
   .input 13 (.triangle 7 14 16 3 3 4),
   .input 14 (.triangle 7 14 17 3 3 4),
   .input 15 (.triangle 7 15 16 3 3 4),
   .input 16 (.triangle 7 15 17 3 3 4),
   .input 17 (.triangle 10 13 36 3 4 3),
   .input 18 (.triangle 10 13 37 3 4 3),
   .input 19 (.triangle 10 14 16 3 3 3),
   .input 20 (.triangle 10 14 37 3 3 3),
   .input 21 (.triangle 10 16 36 1 0 3),
   .input 22 (.triangle 10 16 36 2 0 3),
   .input 23 (.triangle 10 16 36 4 0 3),
   .input 24 (.triangle 14 17 37 3 0 1),
   .input 25 (.triangle 14 17 37 3 0 2),
   .input 26 (.triangle 14 17 37 3 0 4),
   .input 27 (.triangle 15 16 36 1 0 3),
   .input 28 (.triangle 15 16 36 2 0 3),
   .input 29 (.triangle 15 16 36 4 0 3),
   .input 30 (.triangle 15 17 37 1 0 3),
   .input 31 (.triangle 15 17 37 2 0 3),
   .input 32 (.triangle 15 17 37 4 0 3),
   .input 33 (.named 6 7 3 4 1),
   .input 34 (.named 6 7 3 4 2),
   .input 35 (.named 6 14 3 3 1),
   .input 36 (.named 6 14 3 3 2),
   .input 37 (.named 6 36 3 0 3),
   .input 38 (.named 6 37 3 0 3),
   .input 39 (.named 15 6 3 3 1),
   .input 40 (.named 15 6 3 3 2),
   .input 41 (.named 15 10 3 3 1),
   .input 42 (.named 15 10 3 3 2),
   .input 43 (.named 15 13 3 4 1),
   .input 44 (.named 15 13 3 4 2),
   .learned 45 0x223,
   .learned 46 0x225,
   .learned 47 0x2a0c4,
   .learned 48 0x2e209,
   .learned 49 0x313d0,
   .learned 50 0xa924d4,
   .learned 51 0x3024a,
   .learned 52 0x33411,
   .learned 53 0x3179f8028c642a1478830659eb,
   .learned 54 0x141,
   .learned 55 0xa81,
   .learned 56 0xa42,
   .learned 57 0x142,
   .learned 58 0x3375e7c2,
   .learned 59 0x16071,
   .learned 60 0x301,
   .learned 61 0xc41,
   .learned 62 0x402,
   .learned 63 0x402,
   .learned 64 0x26087,
   .learned 65 0x290c8,
   .learned 66 0x29109,
   .learned 67 0xc84,
   .learned 68 0xf820c4,
   .learned 69 0x482,
   .learned 70 0x32042]

/-- The rows 0 to 70 are correct. -/
theorem part10_688_0 :
    partOk Bounded2997.C board10_688 db10_688 13 6 rows10_688_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
