/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_89 of $2997_{3013}$

The board of the chart 89 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_89.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_89. -/
def board8_89 : Board :=
  ⟨34,
    (words [0x842108410842101, 0xc2218c22088220a1, 0x820a08220886110, 0x7bdeb5ad6b5ad611,
        0xf7bdef7bdef7bdef, 0x6b588410448f7bde, 0xdef7bdef7ad6b5ad, 0x3def7bdef7bdef7b,
        0x5ad6b5ad62082222, 0xf7bdef7bdef7bdeb, 0x111088f7bdef7bde, 0xdef7ad6b5ad6b584,
        0xbdef7bdef7bdef7b, 0x5ad608884123def7, 0xf7bdef7bdeb5ad6b, 0xf7bdef7bdef7bde,
        0x6420c6306d6b5ad, 0x8c6f7bdef7bde421, 0x5ad6b40c6f78c631, 0x423de420c831826b,
        0x6f7bc631bdef7bde, 0xc131ad6b5ad0318c, 0xbde423def7908418, 0x40c6318c637bdef7,
        0x320c6098c6b5ad6b, 0xef7908423def7bde, 0xd6b5ad0f78c6f7bd, 0x8c6318c6304c6422,
        0x7bdef2108f7bdef7, 0x320c8b5ad6b43def, 0xef78c6f78c631826, 0xd0f7bde4211ef7bd,
        0x8c13190841ad6b5a, 0x7bde318c6318c6f7, 0xb5ad6b43de423def, 0x6318c6098c632108,
        0xdef7bdef7bdef78c, 0xbdef23def7bc2423, 0xfffffffff304de31, 0xf13fffffffffffff,
        0x6378c6f7bc8f7bde, 0xffffffffffffffc2, 0xbdef7bc2ffffffff, 0xfcc1ffcc6f1bde47,
        0xffffffffffffffff, 0x6f791ef7bdef13ff, 0xfffffff09bff31bc, 0xbc2fffffffffffff,
        0xfcc637bc8f7bdef7, 0xffffffffff307fff, 0xef7bdef13fffffff, 0x26fffff318def23d,
        0xfffffffffffffffc, 0x791ef7bdef7bc2ff, 0x318c1ffffffffc6f, 0xef1bffffffffffff,
        0xfff1bde47bdef7bd, 0xfffffcc609bfffff, 0x7bdef7bc6fffffff, 0xffffffffc6f791ef,
        0xfffffffffff304c6, 0xde47bdef7bdef13f, 0xc2631bffffffff1b, 0x7bc2ffffffffffff,
        0xfffdef23de31bdef, 0xff98c1ffffffffff, 0xc6f7bdef1bffffff, 0xfffffffff7bc8f78,
        0xfffffffe609bffff, 0xf23de31bdef7bc4f, 0x6fffffffffffffde, 0xdef0bffffffff84c,
        0xffff791ef1bc6f7b, 0x183fffffffffffff, 0xf1bdef7bc6fffff3, 0xfffffffffde47bc6,
        0xffffcc137fffffff, 0x91ef1bc6f7bdef13, 0xfffffffffffffff7, 0xf7bc2fffff098dff,
        0xffffc8f78c637bde, 0xffffffffffffffff, 0x8def7bdef13ff307, 0xffffffffff23de31,
        0xffc26fffffffffff, 0xef7bc631bdef7bc2, 0xffffffffffffffd1, 0xbdef10c1ffffffff,
        0xffff47bdef18c6f7, 0xffffffffffffffff, 0x9bff]),
    (words [0x0, 0xf8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x3b00000000000, 0x0, 0x0, 0x33400000, 0x0, 0x0, 0x30e, 0x0, 0xf0100000000000,
        0x0, 0x0, 0x1c00030000, 0x0, 0x1400000000000000, 0x38000, 0x0, 0x300000e000000000, 0x0,
        0x0, 0x3000001c000])⟩

/-- The clauses of the refutation of the board 8_89. -/
def db8_89 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x10ac854) (.leaf 0x108d)) (.leaf 0x324190c855)) (.fork
      (.fork (.leaf 0x2106c87) (.leaf 0xc90)) (.leaf 0x4232104873))) (.fork (.fork (.fork
      (.leaf 0x1912c87) (.leaf 0xc87)) (.leaf 0x324190c857)) (.fork (.fork (.leaf 0x211ac91)
      (.leaf 0x0)) (.leaf 0x1920c86)))) (.fork (.fork (.fork (.fork (.leaf 0x10e8872)
      (.leaf 0x1082)) (.leaf 0x3249910855)) (.fork (.fork (.leaf 0x2106c89) (.leaf 0xc92))
      (.leaf 0x4232104875))) (.fork (.fork (.fork (.leaf 0x1926c91) (.leaf 0xc89))
      (.leaf 0x3249910857)) (.fork (.leaf 0x211ac93) (.leaf 0x1924c88)))))

end RACatalog.S4N0.RA2997
