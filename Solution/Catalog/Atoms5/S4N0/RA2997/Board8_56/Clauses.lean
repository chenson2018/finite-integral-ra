/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_56 of $2997_{3013}$

The board of the chart 56 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db8_56.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_56. -/
def board8_56 : Board :=
  ⟨36,
    (words [0x842108410842101, 0xc6110c22184430a1, 0x8282088220886110, 0x7ad6b5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7ad6b5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7ad6b5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7ad6b5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7ad6,
        0xd0f7bdef7bdef7bd, 0xc6420c6306d6b5a, 0x7bdef7bdef7bc842, 0xb5ad0f7bde318c63,
        0xef78c8418c609ad6, 0xdef7bdef7bde4211, 0xad6b5ad0f78c631b, 0x7bdef7908318c131,
        0xf7bdef7bdef2108f, 0x631ad6b5ad0318c6, 0xdef7bdef78c83182, 0x8c6f7bdef210847b,
        0x4c6322d6b5ad0f7, 0xf7bdef7bc6319063, 0x31bdef790847bde, 0x6098c6422d6b5ad,
        0xbdef7bde318c6319, 0x5ad031bde423def7, 0xf78c13190841ad6b, 0xef18c6318c6318de,
        0xd6b5ad0f7908f7bd, 0xbdef7826420c831a, 0x18c637bdef18c6f7, 0xf23def7bc2423de3,
        0xffffe6307de31bde, 0xffffffffffffffff, 0xbdef23def7bc6fff, 0xfffffffe609bde31,
        0xffffffffffffffff, 0xe31bdef23def7bc4, 0xffffffffffe131bd, 0xbc2fffffffffffff,
        0xffc637bde47bdef7, 0xffffffffff3183ff, 0xef7bc6ffffffffff, 0xdffffc637bde47bd,
        0xfffffffffffff304, 0x7bdef7bc4fffffff, 0x98dffffc637bde4, 0xffffffffffffffff,
        0xc8f7bdef7bc2ffff, 0x8c1fffffffcc6f7b, 0xfffffffffffffff9, 0xf7bc8f7bdef7bc6f,
        0xff9826fffffffcc6, 0xc4ffffffffffffff, 0xcc6f7bc8f7bdef7b, 0xfffff84c6fffffff,
        0xf7bc2fffffffffff, 0xffffc6f791ef7bde, 0xfff98c60ffffffff, 0xbdef7bc6ffffffff,
        0xfffffffc6f791ef7, 0xffffff98c137ffff, 0xef7bdef7bc6fffff, 0xffffffffffc6f791,
        0xfffffffff982637f, 0x791ef7bdef7bc4ff, 0x37fffffffffffc6f, 0x2fffffffffff84c6,
        0xdef23def1bdef7bc, 0xfffffffffffffffc, 0x7bc6fffffffcc60f, 0xffcdef23def1bdef,
        0x137fffffffffffff, 0xdef7bc4fffffffcc, 0xfffffcdef23def1b, 0xfc2637ffffffffff,
        0x31bdef7bc2ffffff, 0xffffffffcde47bde, 0xff307fffffffffff, 0xbde31bdef7bc4fff,
        0xfffffffffffcde47, 0xfffff09bffffffff, 0x8f78c637bdef7bc2, 0xfffffffffffffffc,
        0xbc4ffcc1ffffffff, 0xffc8f78c637bdef7, 0xffffffffffffffff, 0xef7bc2ffc26fffff,
        0xffffd1e31bc6f7bd, 0xffffffffffffffff, 0x7bdef7bc4307ffff, 0xfffffffd1e31bc6f,
        0xffffffffffffffff, 0x9bf]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x1cc00000000000, 0x0, 0x0, 0xe1800000000, 0x0, 0x0, 0x703000000, 0x0, 0x0,
        0x7801000, 0x0, 0x400000000000000, 0x38002, 0x0, 0x20c00000000000, 0xc0, 0x0,
        0x3000003800000000, 0x0, 0x0, 0xc00000d000000])⟩

/-- The clauses of the refutation of the board 8_56. -/
def db8_56 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x8ec8ea) (.leaf 0xf62f58)) (.leaf 0x9c09b68eb)) (.fork
      (.fork (.leaf 0xf579b7) (.leaf 0xf59)) (.leaf 0xf60f56e8d))) (.fork (.fork (.fork
      (.leaf 0xf59f57) (.leaf 0x9b6)) (.leaf 0xf60f56e8b)) (.fork (.fork (.leaf 0xf619c1)
      (.leaf 0xf62)) (.leaf 0xf60f56)))) (.fork (.fork (.fork (.fork (.leaf 0xe8ce8a)
      (.leaf 0x9c1)) (.leaf 0x9c09b68ed)) (.fork (.fork (.leaf 0xf599b7) (.leaf 0xf60))
      (.leaf 0xf62f58e8d))) (.fork (.fork (.fork (.leaf 0xf63f61) (.leaf 0xf57))
      (.leaf 0xf62f58e8b)) (.fork (.fork (.leaf 0xf639c1) (.leaf 0x0)) (.leaf 0x9c09b6)))))

end RACatalog.S4N0.RA2997
