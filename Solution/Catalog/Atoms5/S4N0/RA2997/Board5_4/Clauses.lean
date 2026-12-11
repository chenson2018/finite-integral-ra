/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 5_4 of $2997_{3013}$

The board of the chart 4 of the far graphs on 5 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db5_4.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 5_4. -/
def board5_4 : Board :=
  ⟨28,
    (words [0x6142108410842101, 0x4431844318443088, 0xad6b584420828218, 0x7bdef7bdef7bdef5,
        0xb588410448f7bdef, 0xef7bdef7bdef5ad6, 0x8208888f7bdef7bd, 0xbdef7bdef5ad6b58,
        0x1088f7bdef7bdef7, 0xf7bdef5ad6b58411, 0x8f7bdef7bdef7bde, 0xdef5ad6b58222104,
        0xbdef7bdef7bdef7b, 0x20c8306d6b5ad0f7, 0xf7bc6318def79084, 0x609ad6b5ad0318de,
        0xdef7bc8423def210, 0x2d6b5ad0318c6318, 0x211ef78c6318c132, 0xb5ad0f7bdef7bc84,
        0x631bdef182641ad6, 0xd0f7bc84211ef7bc, 0x8c6304c6422d6b5a, 0x211ef7bdef7bc631,
        0x9bc6f23def7bc24, 0xfffffffffffffcc6, 0xc6f23def7bc6ffff, 0xffffffffffcc131b,
        0x23def7bc4fffffff, 0xfffffffc2631bc6f, 0xef7bc2ffffffffff, 0xe6307fff98de47bd,
        0xbc6fffffffffffff, 0x9bfff98de47bdef7, 0xfffffffffffffe60, 0xff98de47bdef7bc4,
        0xffffffffffe131bf, 0xbc8f1bdef7bc2fff, 0xffe63183ffffffff, 0xf1bdef7bc6ffffff,
        0x6304dffffffffbc8, 0xdef7bc6ffffffffe, 0x8dffffffffbc8f1b, 0x7bc4ffffffffe609,
        0xfffffffbc8f1bdef, 0x2ffffffffe1318df, 0xffff91e37bdef7bc, 0xfe63183fffffffff,
        0xf91e37bdef7bc6ff, 0x304dffffffffffff, 0xe37bdef7bc6fffe6, 0xdfffffffffffff91,
        0xbdef7bc4fffe6098, 0xfffffffffff91e37, 0xf7bc2fffe1318dff, 0xfffffffa3de31bde,
        0xc63183ffffffffff, 0xffffa3de31bdef7b, 0x4dfffffffffffff, 0xfa3de31bdef7bc43,
        0xffffffffffffffff, 0x98d]),
    (words [0x0, 0x3e00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x3d000000000, 0x0, 0x1c6000000000000, 0x0, 0x400000000000000, 0x1e0, 0x0, 0x1e00080, 0x0,
        0xe0000c0000])⟩

/-- The clauses of the refutation of the board 5_4. -/
def db5_4 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe00de) (.leaf 0xbd5))
      (.leaf 0x78677c7727686ef)) (.fork (.leaf 0x9a5773) (.leaf 0x77d0e9))) (.fork (.fork
      (.leaf 0x775773) (.leaf 0xbde9ae77e0e9)) (.fork (.leaf 0xbd5773) (.leaf 0x787)))) (.fork
      (.fork (.fork (.fork (.leaf 0x6ee6ec) (.leaf 0xdf)) (.leaf 0xbd49a47740df)) (.fork
      (.leaf 0x9b9787) (.leaf 0x78677c772))) (.fork (.fork (.leaf 0x789787) (.leaf 0xbe89b8788))
      (.fork (.leaf 0xbe9787) (.leaf 0x775))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xea0e8)
      (.leaf 0xe1)) (.leaf 0xbca99a76a)) (.fork (.leaf 0x9af77d) (.leaf 0x769))) (.fork (.fork
      (.leaf 0x77f77d) (.leaf 0xbde9ae77e0eb)) (.fork (.leaf 0xbdf77d) (.leaf 0x772)))) (.fork
      (.fork (.fork (.fork (.leaf 0x76b769) (.leaf 0x0)) (.leaf 0xbd49a47740e1)) (.fork
      (.leaf 0xbcb769) (.leaf 0x77d))) (.fork (.fork (.leaf 0x99b769) (.leaf 0x7730e1)) (.fork
      (.leaf 0x78677c7727686ed) (.leaf 0x9a5))))))

end RACatalog.S4N0.RA2997
