/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_59 of $2997_{3013}$

The board of the chart 59 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_59.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_59. -/
def board8_59 : Board :=
  ⟨36,
    (words [0x842108410842101, 0xc6110c22184430a1, 0x8282088220886110, 0x7ad6b5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7ad6b5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7ad6b5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7ad6b5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7ad6,
        0xd0f7bdef7bdef7bd, 0xc8320c6306d6b5a, 0x7bdef7bdef7bc842, 0xb5ad0f78c6f78c63,
        0xef78c8418c609ad6, 0xdef7bdef7bde4211, 0xad6b5ad0f78c631b, 0x7bdef78c8418c131,
        0x31bdef7bdef2108f, 0x631ad6b5ad0f78c6, 0xdef7bdef79063182, 0xbdef7bdef210847b,
        0x4c6322d6b5ad031, 0xf7bdef7bc6319063, 0x31bdef790847bde, 0x6098c841ad6b5ad,
        0xbdef18c6318def79, 0x5ad031bde423def7, 0x318c1318c8422d6b, 0xef7bdef18c6318c6,
        0xd6b5ad0f7908f7bd, 0xbdef78264210631a, 0x18c6318c637bdef7, 0xf23def7bc2423de3,
        0xffffe6307c6f1bde, 0xffffffffffffffff, 0xbdef23def7bc6fff, 0xfffffffe609bc6f1,
        0xffffffffffffffff, 0x6f1bdef23def7bc4, 0xffffffffffe131bc, 0xbc2fffffffffffff,
        0xffc637bde47bdef7, 0xffffffffff3183ff, 0xef7bc6ffffffffff, 0xdffffc637bde47bd,
        0xfffffffffffff304, 0x7bdef7bc4fffffff, 0x98dffffc637bde4, 0xffffffffffffffff,
        0xc8f7bdef7bc2ffff, 0x8c1ffffffffc637b, 0xfffffffffffffff9, 0x37bc8f7bdef7bc6f,
        0xff9826ffffffffc6, 0xc4ffffffffffffff, 0xfc637bc8f7bdef7b, 0xfffff84c6fffffff,
        0xf7bc2fffffffffff, 0xfffcdef791ef7bde, 0xfff98c60ffffffff, 0xbdef7bc6ffffffff,
        0xffffffcdef791ef7, 0xffffff98c137ffff, 0xef7bdef7bc6fffff, 0xfffffffffcdef791,
        0xfffffffff982637f, 0x791ef7bdef7bc4ff, 0x37ffffffffffcdef, 0x2fffffffffff84c6,
        0xdef23def1bdef7bc, 0xfffffffffffffffc, 0x7bc6fffffffcc60f, 0xffcdef23def1bdef,
        0x137fffffffffffff, 0xdef7bc4fffffffcc, 0xfffffcdef23def1b, 0xfc2637ffffffffff,
        0x37bdef7bc2ffffff, 0xffffffffcde47bc6, 0xff307fffffffffff, 0xbc637bdef7bc4fff,
        0xfffffffffffcde47, 0xfffff09bffffffff, 0x8f7bc631bdef7bc2, 0xfffffffffffffffc,
        0xbc4ffcc1ffffffff, 0xffc8f7bc631bdef7, 0xffffffffffffffff, 0xef7bc2ffc26fffff,
        0xffffd1e318def7bd, 0xffffffffffffffff, 0x7bdef7bc4307ffff, 0xfffffffd1e318def,
        0xffffffffffffffff, 0x9bf]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x1d400000000000, 0x0, 0x0, 0xe1800000000, 0x0, 0x0, 0x701800000, 0x0, 0x0,
        0x7802000, 0x0, 0x400000000000000, 0x38002, 0x0, 0x21800000000000, 0xc0, 0x0,
        0x3000001c00000000, 0x0, 0x0, 0xc00000e000000])⟩

/-- The clauses of the refutation of the board 8_59. -/
def db8_59 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x1a48d22) (.leaf 0x138f)) (.leaf 0x37e1bdcd23)) (.fork
      (.fork (.leaf 0x271edef) (.leaf 0xdee)) (.leaf 0x4e6271d165))) (.fork (.fork (.fork
      (.leaf 0x1bf6df9) (.leaf 0xdf9)) (.leaf 0x37e1bdcd25)) (.fork (.fork (.leaf 0x2732df9)
      (.leaf 0x0)) (.leaf 0x1bf0dee)))) (.fork (.fork (.fork (.fork (.leaf 0x1be2def)
      (.leaf 0x1398)) (.leaf 0x37e9be0d23)) (.fork (.fork (.leaf 0x271edf1) (.leaf 0xdf0))
      (.leaf 0x4e6271d167))) (.fork (.fork (.fork (.leaf 0x22cd164) (.leaf 0xdfb))
      (.leaf 0x37e9be0d25)) (.fork (.leaf 0x2732dfb) (.leaf 0x1bf4df0)))))

end RACatalog.S4N0.RA2997
