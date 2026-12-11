/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_87 of $2997_{3013}$

The board of the chart 87 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_87.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_87. -/
def board8_87 : Board :=
  ⟨36,
    (words [0x842108410842101, 0xc2218c22184430a1, 0x8282088611044110, 0x7ad6b5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7ad6b5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7ad6b5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7ad6b5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7ad6,
        0xd0f7bdef7bdef7bd, 0xc6420c6306d6b5a, 0x7bdef7bdef7bc842, 0xb5ad0f7bdef18c63,
        0xef78c8320c609ad6, 0xc637bdef7bde4211, 0xad6b5ad0f78c637b, 0x7bdef78c6418c131,
        0xf18def7bde42108f, 0x631ad6b5ad0f7bde, 0xdef7bdef79083182, 0x8c637bdef2108f7b,
        0x4c6422d6b5ad031, 0xf7bde318c6319063, 0x31bdef7bc847bde, 0x6098c8322d6b5ad,
        0xbde318c6f7bc6319, 0x5ad031bdef211ef7, 0xf78c13190641ad6b, 0xef18c6f7bde318de,
        0xd6b5ad0f790847bd, 0xbdef78264210631a, 0x18c6318c6f7bdef7, 0xf23def7bc2423def,
        0xffffe6307de31bde, 0xffffffffffffffff, 0xbdef23def7bc6fff, 0xfffffffe609bde31,
        0xffffffffffffffff, 0xe31bdef23def7bc4, 0xffffffffffe131bd, 0xbc2fffffffffffff,
        0xffc6f1bde47bdef7, 0xffffffffff3183ff, 0xef7bc6ffffffffff, 0xdffffc6f1bde47bd,
        0xfffffffffffff304, 0x7bdef7bc4fffffff, 0x98dffffc6f1bde4, 0xffffffffffffffff,
        0xc8f7bdef7bc2ffff, 0x8c1ffffffffde37b, 0xffffffffffffff31, 0x37bc8f7bdef7bc6f,
        0xf31826ffffffffde, 0xc6ffffffffffffff, 0xfde37bc8f7bdef7b, 0xffff304c6fffffff,
        0xf7bc4fffffffffff, 0xffffde37bc8f7bde, 0xfffffff098c6ffff, 0xbdef7bc2ffffffff,
        0xffffffcc6f791ef7, 0xffffff98c1ffffff, 0xef7bdef7bc6fffff, 0xfffffffffcc6f791,
        0xfffffffff9826fff, 0x791ef7bdef7bc4ff, 0xffffffffffffcc6f, 0x2fffffffffff84c6,
        0xdef23de31bdef7bc, 0xfffffffffffffffc, 0x7bc4ffffffffe60f, 0xffcdef23de31bdef,
        0x137fffffffffffff, 0xdef7bc2ffffffffe, 0xfffffcde47bc6f1b, 0x983fffffffffffff,
        0xf1bdef7bc4ffffff, 0xffffffffcde47bc6, 0xfff84dffffffffff, 0x8de37bdef7bc2fff,
        0xffffffffffffc8f7, 0xffcc60ffffffffff, 0x8f78de37bdef7bc6, 0xfffffffffffffffc,
        0xbc4ffcc137ffffff, 0xffc8f78de37bdef7, 0xffffffffffffffff, 0xef7bc2ffc2637fff,
        0xffffd1e318def7bd, 0xffffffffffffffff, 0x7bdef7bc4307ffff, 0xfffffffd1e318def,
        0xffffffffffffffff, 0x9bf]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x1cc00000000000, 0x0, 0x0, 0xe1400000000, 0x0, 0x0, 0xf00800000, 0x0, 0x0,
        0x7003000, 0x0, 0xc00000000000000, 0x18002, 0x0, 0x21400000000000, 0x60, 0x0,
        0x3800002800000000, 0x0, 0x0, 0xc00000e000000])⟩

/-- The clauses of the refutation of the board 8_87. -/
def db8_87 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x1494a48) (.leaf 0x1614b00)) (.leaf 0x2c29600a49))
      (.fork (.fork (.leaf 0x2412b01) (.leaf 0xb0b)) (.leaf 0x484a410ff5))) (.fork (.fork (.fork
      (.leaf 0x2417209) (.leaf 0x1212)) (.leaf 0x484a410ff3)) (.fork (.fork (.leaf 0x2426b0b)
      (.leaf 0xb00)) (.leaf 0x242920a)))) (.fork (.fork (.fork (.fork (.leaf 0x1fe8ff2)
      (.leaf 0x1209)) (.leaf 0x2c29600a4b)) (.fork (.fork (.leaf 0x2416b01) (.leaf 0x120a))
      (.leaf 0x4852414ff5))) (.fork (.fork (.fork (.leaf 0x242b213) (.leaf 0x1215))
      (.leaf 0x4852414ff3)) (.fork (.fork (.leaf 0x242ab0b) (.leaf 0x0)) (.leaf 0x2425208)))))

end RACatalog.S4N0.RA2997
