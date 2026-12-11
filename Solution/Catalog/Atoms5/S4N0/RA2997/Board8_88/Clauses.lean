/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_88 of $2997_{3013}$

The board of the chart 88 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db8_88.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_88. -/
def board8_88 : Board :=
  ⟨36,
    (words [0x842108410842101, 0xc2218c22184430a1, 0x8282088220882218, 0x7ad6b5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7ad6b5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7ad6b5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7ad6b5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7ad6,
        0xd0f7bdef7bdef7bd, 0xc6420c6306d6b5a, 0x7bdef7bdef7bc842, 0xb5ad0f7bde318c6f,
        0xef78c8320c609ad6, 0xc6f7bdef7bde4211, 0xad6b5ad0f78c6f78, 0x7bdef78c6418c131,
        0x31bdef7bde42108f, 0x631ad6b5ad0f7bde, 0xdef7bdef78c83182, 0x8c6f7bde42108f7b,
        0x4c6422d6b5ad0f7, 0xf7bde318c6319063, 0x31bdef7908f7bde, 0x6098c8322d6b5ad,
        0xbde318c6f7bc6319, 0x5ad031bde423def7, 0xf79013190641ad6b, 0xe318c6f7bde318de,
        0xd6b5ad031908f7bd, 0xbdef7828420c631a, 0x18c6f7bdef7bdef7, 0xf23def7bc2420c63,
        0xffffe6307de31bde, 0xffffffffffffffff, 0xbdef23def7bc6fff, 0xfffffffe609bde31,
        0xffffffffffffffff, 0xe31bdef23def7bc4, 0xffffffffffe131bd, 0xbc2fffffffffffff,
        0xffc6f1bde47bdef7, 0xffffffffff3183ff, 0xef7bc6ffffffffff, 0xdffffc6f1bde47bd,
        0xfffffffffffff304, 0x7bdef7bc4fffffff, 0x98dffffc6f1bde4, 0xffffffffffffffff,
        0xc8f7bdef7bc2ffff, 0x8c1ffffffffde37b, 0xffffffffffffff31, 0x37bc8f7bdef7bc6f,
        0xf31826ffffffffde, 0xc6ffffffffffffff, 0xfde37bc8f7bdef7b, 0xffff304c6fffffff,
        0xf7bc4fffffffffff, 0xffffde37bc8f7bde, 0xfffffff098c6ffff, 0xbdef7bc2ffffffff,
        0xfffffffc6f791ef7, 0xfffff318c1ffffff, 0xef7bdef7bc6fffff, 0xffffffffffc6f791,
        0xffffffff31826fff, 0x791ef7bdef7bc6ff, 0xfffffffffffffc6f, 0x4ffffffffff304c6,
        0xc6f791ef7bdef7bc, 0x8c6fffffffffffff, 0x7bc2ffffffffff09, 0xffcdef23de31bdef,
        0x1fffffffffffffff, 0xdef7bc4fffffffcc, 0xfffffcdef23de31b, 0xfc26ffffffffffff,
        0xf1bdef7bc2ffffff, 0xffffffffcde47bc6, 0xff307fffffffffff, 0xbc6f1bdef7bc4fff,
        0xfffffffffffcde47, 0xfffff09bffffffff, 0x8f78de37bdef7bc2, 0xffffffffffffffcc,
        0xbc4ffcc1ffffffff, 0xfcc8f78de37bdef7, 0xffffffffffffffff, 0xef7bc2ffc26fffff,
        0xffffd0631bdef7bd, 0xffffffffffffffff, 0x7bdef7bc4307ffff, 0xfffffffd0631bdef,
        0xffffffffffffffff, 0x9bf]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x1cc00000000000, 0x0, 0x0, 0xe1400000000, 0x0, 0x0, 0xf00800000, 0x0, 0x0,
        0xf001000, 0x0, 0xc00000000000000, 0x30002, 0x0, 0x21400000000000, 0xc0, 0x0,
        0x3000022800000000, 0x0, 0x0, 0xc00001c000000])⟩

/-- A part of `db8_88`. -/
def db8_88_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23b08ea) (.leaf 0x10c1))
      (.leaf 0x2e59b3c6cdd)) (.fork (.leaf 0xb98ee61) (.leaf 0xae413794838f3e))) (.fork (.fork
      (.fork (.leaf 0x432d0c7) (.leaf 0xf49)) (.leaf 0x2b92ae213774840f40)) (.fork
      (.leaf 0x484cb0b) (.leaf 0x3d38f44)))) (.fork (.fork (.fork (.fork (.leaf 0x3d64f53)
      (.leaf 0x1215)) (.leaf 0x121e4850ff5)) (.fork (.leaf 0x2e57) (.leaf 0x3d88f58))) (.fork
      (.fork (.leaf 0x4e3138a) (.leaf 0x2e62b96138b42f0f54)) (.fork (.leaf 0xaddd0c1)
      (.leaf 0x2e59487cf59))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d14f3f)
      (.leaf 0x2ce3)) (.leaf 0xb142c28a4b)) (.fork (.leaf 0x2b87) (.leaf 0xb98138d42e8f52))) (.fork
      (.fork (.fork (.leaf 0x487d219) (.leaf 0x2ce4)) (.leaf 0x2cfab3c13814868f4a)) (.fork
      (.leaf 0x2b833d8cf45) (.leaf 0xae21377484120e3d00f3e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fd0ff2) (.leaf 0xb15)) (.leaf 0xf623d60e8d)) (.fork (.leaf 0x43049b7)
      (.leaf 0xbf22fbe4310f5c))) (.fork (.fork (.leaf 0xae4eb91) (.leaf 0x2fcabf013954318f5e))
      (.fork (.leaf 0xb37d21f) (.leaf 0xf5f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a08e80) (.leaf 0x10c7)) (.leaf 0x2fc9b3e6ce5)) (.fork (.leaf 0x2b73)
      (.leaf 0xb3c13834868f4a))) (.fork (.fork (.fork (.leaf 0x485520f) (.leaf 0x2ceb))
      (.leaf 0x2b92ae213794840f40)) (.fork (.leaf 0x487cb15) (.leaf 0xb3e2cee4860f48)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3d8cf5d) (.leaf 0x1219)) (.leaf 0x9c026d88ed)) (.fork
      (.leaf 0x3d649b7) (.leaf 0xb98ae5842f0f54))) (.fork (.fork (.leaf 0x2b78addab74adcab70)
      (.leaf 0x2e62b96138d42f0f54)) (.fork (.leaf 0xb38d0cb) (.leaf 0xf59))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3d3cf49) (.leaf 0x2fc0)) (.leaf 0xf4e3d10e83)) (.fork (.leaf 0x2ce7)
      (.leaf 0xbf013974318f5e))) (.fork (.fork (.fork (.leaf 0x4de1376) (.leaf 0x2cf9))
      (.leaf 0x2cfab3c13834868f4a)) (.fork (.leaf 0x2ceb3d8cf4f) (.leaf 0x12104838b0b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x43050bd) (.leaf 0xf45)) (.leaf 0x10ca4300ff5)) (.fork
      (.leaf 0x3d14b0b) (.leaf 0x2c50b0a))) (.fork (.fork (.leaf 0x2ceab3a2ce6b392ce2)
      (.leaf 0x2fcabf013974318f5e)) (.fork (.leaf 0x2fc1ae26b7f) (.leaf 0x2fc8))))))

/-- A part of `db8_88`. -/
def db8_88_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2928a48) (.leaf 0x10ca))
      (.leaf 0x2e61b3e6cdb)) (.fork (.leaf 0xbf06fbf) (.leaf 0xb3c13814868f4a))) (.fork (.fork
      (.fork (.leaf 0x4851212484120e) (.leaf 0xf4b)) (.leaf 0x2b90ae193794838f3e)) (.fork
      (.leaf 0x4854b0b) (.leaf 0x4879214)))) (.fork (.fork (.fork (.fork (.leaf 0x3d64f55)
      (.leaf 0x121e)) (.leaf 0x9c026d88eb)) (.fork (.leaf 0x2fcb) (.leaf 0x2e6042e8f52))) (.fork
      (.fork (.leaf 0x4e59394) (.leaf 0x2e60b95938d42e8f52)) (.fork (.leaf 0xae050cb)
      (.leaf 0xbf20f63))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d14f41) (.leaf 0x2ce9))
      (.leaf 0xf4e3d10e81)) (.fork (.leaf 0x2cd9) (.leaf 0xbf013954318f5e))) (.fork (.fork (.fork
      (.leaf 0x487d21b) (.leaf 0x2cef)) (.leaf 0x2cf8b3b93834860f48)) (.fork (.leaf 0x2ce13d64f4f)
      (.leaf 0x2b88484120e3d00f3e)))) (.fork (.fork (.fork (.fork (.leaf 0x43050bb) (.leaf 0xb0a))
      (.leaf 0x10ca4300ff3)) (.fork (.leaf 0x432c9c1) (.leaf 0x27009b6))) (.fork (.fork
      (.leaf 0x2ce0b37acdcb36acd8) (.leaf 0x2fc8bef93974310f5c)) (.fork (.leaf 0x2e59ae26b75)
      (.leaf 0x9c1)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a30e8a)
      (.leaf 0x2b81)) (.leaf 0xb142c28a49)) (.fork (.leaf 0x2b7b) (.leaf 0xb98138b42e8f52))) (.fork
      (.fork (.fork (.leaf 0x4855211) (.leaf 0x2cf0)) (.leaf 0x2cf8b3b93814860f48)) (.fork
      (.leaf 0x2b793d64f45) (.leaf 0x2e61b966cde487cf59)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d8cf5f) (.leaf 0x121b)) (.leaf 0xf623d60e8b)) (.fork (.leaf 0x3d8c9c1)
      (.leaf 0x2fc04318f5e))) (.fork (.fork (.leaf 0x2b82ae02b7eadf2b7a)
      (.leaf 0x2fc8bef93954310f5c)) (.fork (.leaf 0xb3a50cb) (.leaf 0xf62))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3d3cf4b) (.leaf 0x2b904838f3e)) (.leaf 0x121e4850ff3)) (.fork
      (.leaf 0x2cfb) (.leaf 0x43290c0))) (.fork (.fork (.fork (.leaf 0x4e09380) (.leaf 0x0))
      (.leaf 0x2e60b95938b42e8f52)) (.fork (.leaf 0xadc50c1) (.leaf 0x2b88484120e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x432d0c5) (.leaf 0xf4e)) (.leaf 0x2b90ae193774838f3e)) (.fork
      (.leaf 0x3d3cb15) (.leaf 0x2cf04868f4a))) (.fork (.fork (.leaf 0xb3c6cef)
      (.leaf 0xae413774838f3e)) (.fork (.leaf 0x2fc9ae46b7d) (.leaf 0x9b6))))))

/-- A part of `db8_88`. -/
def db8_88_2 : Bank ℕ :=
  .fork db8_88_0 db8_88_1

/-- The clauses of the refutation of the board 8_88. -/
def db8_88 : Bank ℕ :=
  db8_88_2

end RACatalog.S4N0.RA2997
