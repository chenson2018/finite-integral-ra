/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board6_11.Clauses

/-!
# The board 6_11 of $2997_{3013}$, part 0

The rows 0 to 66 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 66 of the refutation of the board 6_11. -/
def rows6_11_0 : List Row :=
  [.input 0 (.cover 0 27),
   .input 1 (.cover 6 10),
   .input 2 (.distinct 6 26 3 4),
   .input 3 (.distinct 6 27 3 4),
   .input 4 (.distinct 6 28 3 4),
   .input 5 (.cover 9 10),
   .input 6 (.distinct 9 26 3 4),
   .input 7 (.distinct 9 27 3 4),
   .input 8 (.distinct 9 28 3 4),
   .input 9 (.cover 10 11),
   .input 10 (.distinct 11 26 1 2),
   .input 11 (.distinct 11 26 1 4),
   .input 12 (.distinct 11 26 2 4),
   .input 13 (.distinct 11 27 1 2),
   .input 14 (.distinct 11 27 1 4),
   .input 15 (.distinct 11 27 2 4),
   .input 16 (.distinct 11 28 1 2),
   .input 17 (.distinct 11 28 1 4),
   .input 18 (.distinct 11 28 2 4),
   .input 19 (.triangle 6 9 26 3 3 3),
   .input 20 (.triangle 6 9 26 3 3 4),
   .input 21 (.triangle 6 9 26 3 4 3),
   .input 22 (.triangle 6 9 27 3 3 3),
   .input 23 (.triangle 6 9 27 3 3 4),
   .input 24 (.triangle 6 9 27 3 4 3),
   .input 25 (.triangle 6 9 28 3 3 3),
   .input 26 (.triangle 6 9 28 3 3 4),
   .input 27 (.triangle 6 9 28 3 4 3),
   .input 28 (.named 10 6 3 3 1),
   .input 29 (.named 10 6 3 3 2),
   .input 30 (.named 10 9 3 3 1),
   .input 31 (.named 10 9 3 3 2),
   .input 32 (.named 10 11 3 1 1),
   .input 33 (.named 10 11 3 2 1),
   .input 34 (.named 10 11 3 1 2),
   .input 35 (.named 10 11 3 2 2),
   .input 36 (.witness 0 26 4 4 1),
   .input 37 (.witness 0 27 4 4 1),
   .input 38 (.witness 0 27 4 4 2),
   .input 39 (.witness 0 28 4 4 2),
   .learned 40 0x1e1c8,
   .learned 41 0x1f187801,
   .learned 42 0x252cc,
   .learned 43 0x75e5,
   .learned 44 0x2324b,
   .learned 45 0x242cd,
   .learned 46 0x210818a3,
   .learned 47 0x2f24a,
   .learned 48 0x7862,
   .learned 49 0x30515,
   .learned 50 0xb5ee,
   .learned 51 0x3dec420688460e511c76c,
   .learned 52 0x107f20e808896390505d7ad,
   .learned 53 0x11833,
   .learned 54 0x77b31411889253dc76e,
   .learned 55 0xd043,
   .learned 56 0x941,
   .learned 57 0x382,
   .learned 58 0xbc1,
   .learned 59 0xbc2,
   .learned 60 0x2c40fb6e042,
   .learned 61 0x3a5e81,
   .learned 62 0xd046,
   .learned 63 0x341,
   .learned 64 0xbc1,
   .learned 65 0xbc2,
   .learned 66 0x501089]

/-- The rows 0 to 66 are correct. -/
theorem part6_11_0 :
    partOk Bounded2997.C board6_11 db6_11 12 6 rows6_11_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
