/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_44 of $2997_{3013}$

The board of the chart 44 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_44.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_44. -/
def board8_44 : Board :=
  ⟨38,
    (words [0x842108410842101, 0xc6110c22184430a1, 0x822184430886110, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7bdeb, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdef7a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7bde, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdef7, 0x123def7bdef7bdef, 0xeb5ad6b5ad608884,
        0xdef7bdef7bdef7bd, 0xad0f7bdef7bdef7b, 0x20c6420c6306d6b5, 0x37bdef7bdef7bc84,
        0x6b43def7bc6318c6, 0xde3210631826b5ad, 0xbdef7bdef790847b, 0x5ad0f78c6318c6f7,
        0xf7908318c131ad6b, 0xef7bdef2108f7bde, 0xd6b40c6318def7bd, 0xbde418c6098c6b5a,
        0x7bc84211ef7bdef7, 0xb5ad031bdef7bdef, 0x631906304c6322d6, 0x847bdef7bdef7bc,
        0xad6b40c6f7bdef79, 0x18c63182631908b5, 0xf7bdef7bdef78c63, 0x6b5ad0f7bdef2108,
        0xdef78c1318c841ad, 0xbdef7bdef18c6318, 0x5ad6b43de4211ef7, 0xf7bde098c8420c6b,
        0xe318c6318c631bde, 0xdef7bc2423def7bd, 0xfe6307de31bdef23, 0xffffffffffffffff,
        0xf7bdef1bffffffff, 0xff9826f78c6f7bc8, 0xffffffffffffffff, 0x3def7bc4ffffffff,
        0xffe131bde31bdef2, 0xffffffffffffffff, 0xef7bdef0bfffffff, 0xc60fffff18def791,
        0xfffffffffffffffc, 0x7bdef7bc6fffffff, 0x304dffffc637bde4, 0xffffffffffffffff,
        0x1ef7bdef13ffffff, 0xc2637ffff18def79, 0xffffffffffffffff, 0xf7bdef7bc2ffffff,
        0x1fffffffcc6f7bc8, 0xfffffffffffff98c, 0x3def7bdef1bfffff, 0x9bfffffff31bdef2,
        0xfffffffffffffe60, 0x8f7bdef7bc4fffff, 0xc6fffffffcc6f7bc, 0xffffffffffffff84,
        0x7bdef7bdef0bffff, 0xffffffffff37bde4, 0xfffffffffe63183f, 0x1ef7bdef7bc6ffff,
        0xffffffffffcdef79, 0xffffffffff98c137, 0x47bdef7bdef1bfff, 0xfffffffffff37bde,
        0xffffffffffe6098d, 0x91ef7bdef7bc4fff, 0x7ffffffffffcdef7, 0xfffffffffff84c63,
        0x8f7bc6f7bdef0bff, 0xffffffffffff37bc, 0xffffffff3183ffff, 0x23def1bdef7bc6ff,
        0xffffffffffffcdef, 0xffffffffcc137fff, 0xc8f7bc6f7bdef13f, 0xfffffffffffff37b,
        0xfffffffff098dfff, 0x47bde31bdef7bc2f, 0xffffffffffffffde, 0xfffffe6307ffffff,
        0x91ef78c6f7bdef1b, 0xfffffffffffffff7, 0xffffff9826ffffff, 0xe47bde31bdef7bc4,
        0xfffffffffffffffd, 0xbfffffe131bfffff, 0x23def18def7bdef0, 0xffffffffffffffff,
        0x6ffcc60fffffffff, 0xc8f7bc637bdef7bc, 0xffffffffffffffff, 0x13ff304dffffffff,
        0xf23def18def7bdef, 0xffffffffffffffff, 0xc2ffc2637fffffff, 0xd1ef18c6f7bdef7b,
        0xffffffffffffffff, 0xf10c1fffffffffff, 0xf47bc631bdef7bde, 0xffffffffffffffff,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x73000000000000, 0x0, 0x0, 0xe1800000000000, 0x0, 0x0,
        0x1c0c00000000000, 0x0, 0x0, 0x780200000000000, 0x0, 0x0, 0xe00081000000000, 0x0, 0x0,
        0x1c00000c00000000, 0x0, 0x0, 0x3800000600000000, 0x0, 0x0, 0x3000000700000000])⟩

/-- The clauses of the refutation of the board 8_44. -/
def db8_44 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x15d4ae8) (.leaf 0x17bcbd4)) (.leaf 0x2f717a4ae9))
      (.fork (.fork (.leaf 0x2386bd3) (.leaf 0xbdf)) (.leaf 0x47323850d9))) (.fork (.fork (.fork
      (.leaf 0x17bebdd) (.leaf 0x11cc)) (.leaf 0x2f717a4aeb)) (.fork (.fork (.leaf 0x239abdd)
      (.leaf 0xbd4)) (.leaf 0x23991c2)))) (.fork (.fork (.fork (.fork (.leaf 0x17aabd3)
      (.leaf 0x11c3)) (.leaf 0x2f797a8ae9)) (.fork (.fork (.leaf 0x2386bd5) (.leaf 0xbd2))
      (.leaf 0x47323850db))) (.fork (.fork (.fork (.leaf 0x21b50d8) (.leaf 0xbdd))
      (.leaf 0x2f797a8aeb)) (.fork (.fork (.leaf 0x239abdf) (.leaf 0x0)) (.leaf 0x17b8bd2)))))

end RACatalog.S4N0.RA2997
