/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2963.Board4_4.Clauses

/-!
# The board 4_4 of $2963_{3013}$, part 0

The rows 0 to 129 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The rows 0 to 129 of the refutation of the board 4_4. -/
def rows4_4_0 : List Row :=
  [.input 0 (.cover 0 10),
   .input 1 (.cover 0 11),
   .input 2 (.cover 0 12),
   .input 3 (.cover 0 13),
   .input 4 (.cover 0 18),
   .input 5 (.cover 0 19),
   .input 6 (.cover 0 20),
   .input 7 (.cover 0 21),
   .input 8 (.cover 0 22),
   .input 9 (.cover 0 23),
   .input 10 (.cover 0 24),
   .input 11 (.cover 0 25),
   .input 12 (.distinct 6 22 2 3),
   .input 13 (.distinct 6 22 3 4),
   .input 14 (.distinct 6 23 1 3),
   .input 15 (.distinct 6 24 1 3),
   .input 16 (.distinct 6 25 2 3),
   .input 17 (.distinct 6 25 3 4),
   .input 18 (.cover 8 22),
   .input 19 (.distinct 8 22 3 4),
   .input 20 (.cover 8 23),
   .input 21 (.distinct 8 23 1 3),
   .input 22 (.cover 8 24),
   .input 23 (.distinct 8 24 1 3),
   .input 24 (.cover 8 25),
   .input 25 (.distinct 8 25 3 4),
   .input 26 (.cover 18 23),
   .input 27 (.cover 21 23),
   .input 28 (.triangle 0 8 23 4 4 2),
   .input 29 (.triangle 0 8 24 4 4 2),
   .input 30 (.triangle 0 10 11 1 1 1),
   .input 31 (.triangle 0 10 12 2 2 2),
   .input 32 (.triangle 0 10 13 2 2 2),
   .input 33 (.triangle 0 10 23 1 0 2),
   .input 34 (.triangle 0 10 24 1 0 2),
   .input 35 (.triangle 0 11 13 2 2 2),
   .input 36 (.triangle 0 12 13 1 1 1),
   .input 37 (.triangle 0 13 23 1 0 2),
   .input 38 (.triangle 0 13 24 1 0 2),
   .input 39 (.triangle 0 18 19 1 1 1),
   .input 40 (.triangle 0 18 20 2 2 2),
   .input 41 (.triangle 0 18 21 2 2 2),
   .input 42 (.triangle 0 18 23 1 0 2),
   .input 43 (.triangle 0 18 24 1 0 2),
   .input 44 (.triangle 0 19 21 2 2 2),
   .input 45 (.triangle 0 20 21 1 1 1),
   .input 46 (.triangle 0 21 23 1 0 2),
   .input 47 (.triangle 0 21 24 1 0 2),
   .input 48 (.triangle 0 22 23 1 1 1),
   .input 49 (.triangle 0 22 24 2 2 2),
   .input 50 (.triangle 0 22 25 2 2 2),
   .input 51 (.triangle 0 23 25 2 2 2),
   .input 52 (.triangle 0 24 25 1 1 1),
   .input 53 (.triangle 6 8 22 3 3 4),
   .input 54 (.triangle 6 8 25 3 3 4),
   .input 55 (.triangle 6 18 23 1 1 1),
   .input 56 (.triangle 6 19 24 2 0 1),
   .input 57 (.triangle 6 20 24 2 0 1),
   .input 58 (.triangle 6 21 23 1 1 1),
   .input 59 (.triangle 6 23 24 1 1 1),
   .input 60 (.triangle 7 8 22 1 1 1),
   .input 61 (.triangle 7 8 25 1 1 1),
   .input 62 (.triangle 8 11 23 2 0 1),
   .input 63 (.triangle 8 11 24 2 0 1),
   .input 64 (.triangle 8 12 23 2 0 1),
   .input 65 (.triangle 8 12 24 2 0 1),
   .input 66 (.triangle 8 18 23 3 3 3),
   .input 67 (.triangle 8 18 23 3 4 3),
   .input 68 (.triangle 8 21 23 3 3 3),
   .input 69 (.triangle 8 21 23 3 4 3),
   .input 70 (.triangle 8 22 24 2 2 2),
   .input 71 (.triangle 8 22 25 4 2 4),
   .input 72 (.triangle 8 23 24 1 1 1),
   .input 73 (.triangle 8 23 25 2 2 2),
   .input 74 (.triangle 18 21 23 2 2 2),
   .input 75 (.named 6 23 3 0 3),
   .input 76 (.named 6 24 3 0 3),
   .input 77 (.named 8 24 3 0 3),
   .input 78 (.named 9 6 3 3 1),
   .input 79 (.named 9 8 3 3 1),
   .input 80 (.witness 0 8 4 1 4),
   .input 81 (.witness 0 9 4 1 4),
   .input 82 (.witness 0 22 4 2 1),
   .input 83 (.witness 0 22 4 4 1),
   .input 84 (.witness 0 23 4 1 2),
   .input 85 (.witness 0 24 4 1 2),
   .input 86 (.witness 0 25 4 2 1),
   .input 87 (.witness 0 25 4 4 1),
   .learned 88 0x34ab59c39,
   .learned 89 0x2c81,
   .learned 90 0x1e01,
   .learned 91 0x2d01,
   .learned 92 0x1c81,
   .learned 93 0x2d01,
   .learned 94 0x31af61ab6,
   .learned 95 0x2d81,
   .learned 96 0x1c81,
   .learned 97 0x2e01,
   .learned 98 0x1b01,
   .learned 99 0x2e01,
   .learned 100 0x30b369933,
   .learned 101 0x2e81,
   .learned 102 0x1b01,
   .learned 103 0x2f01,
   .learned 104 0x2601,
   .learned 105 0x120110,
   .learned 106 0x11418d,
   .learned 107 0x10420c,
   .learned 108 0xf8289,
   .learned 109 0x1d06,
   .learned 110 0x3181,
   .learned 111 0x1d81,
   .learned 112 0x3301,
   .learned 113 0x2a01,
   .learned 114 0x140119,
   .learned 115 0x134196,
   .learned 116 0x124215,
   .learned 117 0x118292,
   .learned 118 0xa34aa46d5be65e8505e77a16a2c40c2061038791,
   .learned 119 0x1994a0d6c12e5d0c516158bdbb902e9da64ea03071234712,
   .learned 120 0x5e5d06ea466d1ab6c630691,
   .learned 121 0x10522cc410289,
   .learned 122 0x471308c,
   .learned 123 0x511b416,
   .learned 124 0x434e0f28c,
   .learned 125 0xc04103,
   .learned 126 0x3481,
   .learned 127 0x382,
   .learned 128 0xb0119,
   .learned 129 0x11c082]

/-- The rows 0 to 129 are correct. -/
theorem part4_4_0 :
    partOk Bounded2963.C board4_4 db4_4 13 7 rows4_4_0 0 = true := by
  decide +kernel

end RACatalog.S4N0.RA2963
