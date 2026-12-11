/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 5_4 of $2963_{3013}$

The board of the chart 4 of the far graphs on 5 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 1 (db5_4.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 5_4. -/
def board5_4 : Board :=
  ⟨28,
    (words [0x6342108410842101, 0xc6318c6318c6318c, 0xad6b584420828318, 0x7bdef7bdef7bdef5,
        0xb588410448f7bdef, 0xef7bdef7bdef5ad6, 0x8208888f7bdef7bd, 0xbdef7bdef5ad6b58,
        0x1088f7bdef7bdef7, 0xf7bdef5ad6b58411, 0x8f7bdef7bdef7bde, 0xdef5ad6b58222104,
        0xbdef7bdef7bdef7b, 0x2248106d6b5ad0f7, 0xf7bc22105ef79084, 0x208ad6b5ad01109e,
        0x5ef7bc8423def211, 0x2d6b5ad021042210, 0x211ef784420a4192, 0xb5ad0f7bdef7bc84,
        0x2213def083244ad6, 0xd0f7bc84211ef7bc, 0x88410442422d6b5a, 0x211ef7bdef7bc420,
        0x8bc4f23def7bc64, 0xfffffffffffffc82, 0xc4f23def7bc6ffff, 0xffffffffffc41113,
        0x23def7bc6fffffff, 0xfffffffc22213c2f, 0xef7bc6ffffffffff, 0xe4107fff889e47bd,
        0xbc6fffffffffffff, 0x8bfff909e47bdef7, 0xfffffffffffffe20, 0xff905e47bdef7bc6,
        0xffffffffffe1113f, 0xbc8f0bdef7bc6fff, 0xffe42083ffffffff, 0xf13def7bc6ffffff,
        0x41045ffffffffbc8, 0xdef7bc6ffffffffe, 0x89ffffffffbc8f13, 0x7bc6ffffffffe208,
        0xfffffffbc8f0bdef, 0x6ffffffffe11109f, 0xffff91e17bdef7bc, 0xfe42083fffffffff,
        0xf91e27bdef7bc6ff, 0x1045ffffffffffff, 0xe27bdef7bc6fffe4, 0x9fffffffffffff91,
        0xbdef7bc6fffe2088, 0xfffffffffff91e17, 0xf7bc6fffe11109ff, 0xfffffffa3de113de,
        0xc62083ffffffffff, 0xffffa3de213def7b, 0x45fffffffffffff, 0xfa3de20bdef7bc61,
        0xffffffffffffffff, 0x889]),
    (words [0x0, 0x3e00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x3d000000000, 0x0, 0x1c6000000000000, 0x0, 0x400000000000000, 0x1e0, 0x0, 0x1e00080, 0x0,
        0xe0000c0000])⟩

/-- The clauses of the refutation of the board 5_4. -/
def db5_4 : Bank ℕ :=
  (.leaf 0x0)

end RACatalog.S4N0.RA2963
