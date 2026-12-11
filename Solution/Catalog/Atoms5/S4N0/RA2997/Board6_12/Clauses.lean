/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_12 of $2997_{3013}$

The board of the chart 12 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db6_12.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_12. -/
def board6_12 : Board :=
  ⟨30,
    (words [0x2842108410842101, 0x443184430886110c, 0xad6110820a082218, 0x7bdef7bdef7ad6b5,
        0x10448f7bdef7bdef, 0xef7bdeb5ad6b5884, 0xdef7bdef7bdef7bd, 0xad6b5ad620822223,
        0x7bdef7bdef7bdef7, 0xb584111088f7bdef, 0xef7bdef7bdeb5ad6, 0x84123def7bdef7bd,
        0xbdef7ad6b5ad6088, 0x7bdef7bdef7bdef7, 0x41906306d6b5ad0f, 0x6318def7bdef2108,
        0x26b5ad6b40c6f7bc, 0xbde4211ef7908318, 0x5ad0318c637bdef7, 0xf7bde420c131ad6b,
        0x6318def7bc8423de, 0xc6098c8b5ad6b40c, 0x10847bdef7bc6318, 0x1ad6b5ad0f7bdef2,
        0x318c637bde304c84, 0x6b43de4211ef7bc6, 0xc63182632108b5ad, 0x3def7bdef18c6318,
        0x78def23def7bc242, 0xfffffffffff98c13, 0x8f7bdef1bfffffff, 0xfffffe6098de37bc,
        0xbc4fffffffffffff, 0x84c6378def23def7, 0xffffffffffffffff, 0x6f791ef7bdef0bff,
        0xfffffff3183fffcc, 0xbdef7bc6ffffffff, 0xfcc137fff31bde47, 0xf13fffffffffffff,
        0xfffcc6f791ef7bde, 0xffffffffffff098d, 0xbc8f7bdef7bc2fff, 0xffe6307fffffff31,
        0xf7bdef1bffffffff, 0x6fffffffcc6f23de, 0xc4fffffffffff982, 0xfff31bc8f7bdef7b,
        0xfffffffe131bffff, 0x47bc6f7bdef0bfff, 0x60ffffffffffffde, 0xdef7bc6ffffff98c,
        0xfffffffff791ef1b, 0x1bfffffe6304dfff, 0xfffde47bc6f7bdef, 0xff982637ffffffff,
        0x1ef1bdef7bc4ffff, 0x8dffffffffffff79, 0x7bdef0bfffffe131, 0xffffffffc8f18def,
        0x6ffcc60fffffffff, 0xfff23c637bdef7bc, 0x4dffffffffffffff, 0x18def7bdef13ff30,
        0xfffffffffffffc8f, 0xef7bc2ffc2637fff, 0xfffffff47bc631bd, 0xc1fffffffffffff,
        0xfd1ef18c6f7bdef1, 0xffffffffffffffff, 0x9bff]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x1e8000000000, 0x0, 0xc000000000000000, 0x38, 0x0, 0x70300000, 0x0, 0x1e0004000000000,
        0x0, 0x6000000000000000, 0x38000, 0x0, 0x300001c0000])⟩

/-- The clauses of the refutation of the board 6_12. -/
def db6_12 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x108106) (.leaf 0xdfaba281e)) (.fork (.leaf 0xde7809)
      (.leaf 0xb99))) (.fork (.fork (.leaf 0x81f81d) (.leaf 0x809)) (.leaf 0x81c812808771))) (.fork
      (.fork (.fork (.leaf 0x80b809) (.leaf 0x81c812808)) (.fork (.leaf 0xdfb81d) (.leaf 0x0)))
      (.fork (.fork (.leaf 0xb99813) (.leaf 0x812)) (.leaf 0xdf0b98814107)))) (.fork (.fork (.fork
      (.fork (.leaf 0x77076e) (.leaf 0xba281d)) (.fork (.leaf 0xdf1813) (.leaf 0xdf1))) (.fork
      (.fork (.leaf 0xb8f809) (.leaf 0x81d)) (.leaf 0xde6b8e80a))) (.fork (.fork (.fork
      (.leaf 0x815813) (.leaf 0xdf0b98814)) (.leaf 0x81c81280876f)) (.fork (.fork (.leaf 0xba381d)
      (.leaf 0x815)) (.leaf 0xdf0b98814109)))))

end RACatalog.S4N0.RA2997
