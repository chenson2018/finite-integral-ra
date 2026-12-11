/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_32 of $2997_{3013}$

The board of the chart 32 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_32.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_32. -/
def board8_32 : Board :=
  ⟨38,
    (words [0x842108410842101, 0xc2218c22184430a1, 0x8220886110c2218, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7bdeb, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdef7a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7bde, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdef7, 0x123def7bdef7bdef, 0xeb5ad6b5ad608884,
        0xdef7bdef7bdef7bd, 0xad0f7bdef7bdef7b, 0x20c8320c6306d6b5, 0xf7bdef7bdef7bc84,
        0x6b43de31bdef18c6, 0xde3210631826b5ad, 0xbdef7bdef790847b, 0x5ad0f78c6318def7,
        0xf78c8318c131ad6b, 0xef7bde42108f7bde, 0xd6b43de31bdef7bd, 0xbde418c6098c6b5a,
        0x7908423def7bdef7, 0xb5ad031bdef7bdef, 0x631906304c6322d6, 0x8f7bdef7bdef7bc,
        0xad6b40c6f7bdef21, 0x7bde4182631906b5, 0xf7bdef7bdef78c63, 0x6b5ad031bde4211e,
        0xc6318c1318c8422d, 0xbdef7bde318c6318, 0x5ad6b43de423def7, 0xf7bde09908418c6b,
        0x6318c631bdef7bde, 0xdef7bc2423de318c, 0xfe6307c6f1bdef23, 0xffffffffffffffff,
        0xf7bdef1bffffffff, 0xff9826f1bc6f7bc8, 0xffffffffffffffff, 0x3def7bc4ffffffff,
        0xffe131bc6f1bdef2, 0xffffffffffffffff, 0xef7bdef0bfffffff, 0xc60fffff18def791,
        0xfffffffffffffffc, 0x7bdef7bc6fffffff, 0x304dffffc637bde4, 0xffffffffffffffff,
        0x1ef7bdef13ffffff, 0xc2637ffff18def79, 0xffffffffffffffff, 0xf7bdef7bc2ffffff,
        0x1ffffffffc6f7bc8, 0xffffffffffff318c, 0x3def7bdef1bfffff, 0x9bffffffff1bdef2,
        0xffffffffffffcc60, 0x8f7bdef7bc6fffff, 0xc6ffffffffc6f7bc, 0xfffffffffffff304,
        0x23def7bdef13ffff, 0x31bffffffff1bdef, 0xfffffffffffffc26, 0x1ef7bdef7bc2ffff,
        0xffffffffffcdef79, 0xfffffffff318c1ff, 0x47bdef7bdef1bfff, 0xfffffffffff37bde,
        0xfffffffffcc609bf, 0x91ef7bdef7bc6fff, 0xfffffffffffcdef7, 0xffffffffff304c6f,
        0xe47bdef7bdef13ff, 0xffffffffffff37bd, 0xffffffffffc2631b, 0x23def1bdef7bc2ff,
        0xffffffffffffcdef, 0xfffffff98c1fffff, 0xc8f7bc6f7bdef1bf, 0xfffffffffffff37b,
        0xfffffffe609bffff, 0xf23def1bdef7bc4f, 0xfffffffffffffcde, 0xffffffff84c6ffff,
        0x91ef78def7bdef0b, 0xffffffffffffff37, 0xfffff3183fffffff, 0xe47bde37bdef7bc6,
        0xffffffffffffffcd, 0x3ffffcc137ffffff, 0x791ef78def7bdef1, 0xfffffffffffffff3,
        0x2fffff098dffffff, 0xc8f7bc631bdef7bc, 0xffffffffffffffff, 0x13ff307fffffffff,
        0xf23def18c6f7bdef, 0xffffffffffffffff, 0xc2ffc26fffffffff, 0xd1e318def7bdef7b,
        0xffffffffffffffff, 0xf10c1fffffffffff, 0xf478c637bdef7bde, 0xffffffffffffffff,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x75000000000000, 0x0, 0x0, 0xe1800000000000, 0x0, 0x0,
        0x3c0400000000000, 0x0, 0x0, 0xf00200000000000, 0x0, 0x0, 0x1c00081000000000, 0x0, 0x0,
        0x3800020800000000, 0x0, 0x0, 0x3000000700000000, 0x0, 0x0, 0x3000000e00000000])⟩

/-- The clauses of the refutation of the board 8_32. -/
def db8_32 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x18ccc64) (.leaf 0x1ab4d50)) (.leaf 0x3561a9cc65))
      (.fork (.fork (.leaf 0x267ed4f) (.leaf 0xd5b)) (.leaf 0x4d2267d255))) (.fork (.fork (.fork
      (.leaf 0x1ab6d59) (.leaf 0x1348)) (.leaf 0x3561a9cc67)) (.fork (.fork (.leaf 0x2692d59)
      (.leaf 0xd50)) (.leaf 0x269133e)))) (.fork (.fork (.fork (.fork (.leaf 0x1aa2d4f)
      (.leaf 0x133f)) (.leaf 0x3569aa0c65)) (.fork (.fork (.leaf 0x267ed51) (.leaf 0xd4e))
      (.leaf 0x4d2267d257))) (.fork (.fork (.fork (.leaf 0x24ad254) (.leaf 0xd59))
      (.leaf 0x3569aa0c67)) (.fork (.fork (.leaf 0x2692d5b) (.leaf 0x0)) (.leaf 0x1ab0d4e)))))

end RACatalog.S4N0.RA2997
