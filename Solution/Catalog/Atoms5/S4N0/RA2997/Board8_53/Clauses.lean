/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_53 of $2997_{3013}$

The board of the chart 53 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_53.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_53. -/
def board8_53 : Board :=
  ⟨38,
    (words [0x842108410842101, 0xc2218c22184430a1, 0x8220886110c2218, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7bdeb, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdef7a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7bde, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdef7, 0x123def7bdef7bdef, 0xeb5ad6b5ad608884,
        0xdef7bdef7bdef7bd, 0xad0f7bdef7bdef7b, 0x20c6420c6306d6b5, 0xf7bdef7bdef7bc84,
        0x6b43def78c6318c6, 0xde4190631826b5ad, 0xbdef7bdef790847b, 0x5ad031bde318def7,
        0xf78c8318c131ad6b, 0xef7bde42108f7bde, 0xd6b43de31bdef7bd, 0xbde320c6098c6b5a,
        0x7908423def7bdef7, 0xb5ad0f78c6f7bdef, 0x631906304c6322d6, 0x8f7bdef7bdef7bc,
        0xad6b40c6f7bdef21, 0x18c63182631908b5, 0xf7bdef7bdef78c63, 0x6b5ad0f7bde4211e,
        0xdef79013190831ad, 0xbde318c6318c6f7b, 0x5ad6b40c6423def7, 0x37bde0a0c831906b,
        0x631bdef7bdef78c6, 0xdef7bc2420c6f7bc, 0xfe6307de31bdef23, 0xffffffffffffffff,
        0xf7bdef1bffffffff, 0xff9826f78c6f7bc8, 0xffffffffffffffff, 0x3def7bc4ffffffff,
        0xffe131bde31bdef2, 0xffffffffffffffff, 0xef7bdef0bfffffff, 0xc60ffff378def791,
        0xfffffffffffffffc, 0x7bdef7bc6fffffff, 0x304dfffcde37bde4, 0xffffffffffffffff,
        0x1ef7bdef13ffffff, 0xc2637fff378def79, 0xffffffffffffffff, 0xf7bdef7bc2ffffff,
        0x1ffffffffc6f7bc8, 0xffffffffffff318c, 0x3def7bdef1bfffff, 0x9bffffffff1bdef2,
        0xffffffffffffcc60, 0x8f7bdef7bc6fffff, 0xc6ffffffffc6f7bc, 0xfffffffffffff304,
        0x23def7bdef13ffff, 0x31bffffffff1bdef, 0xfffffffffffffc26, 0x1ef7bdef7bc2ffff,
        0xfffffffffffc6f79, 0xfffffffff318c1ff, 0x47bdef7bdef1bfff, 0xffffffffffff1bde,
        0xfffffffffcc609bf, 0x91ef7bdef7bc6fff, 0xffffffffffffc6f7, 0xffffffffff304c6f,
        0xe47bdef7bdef13ff, 0xfffffffffffff1bd, 0xffffffffffc2631b, 0x23def1bdef7bc2ff,
        0xffffffffffffcdef, 0xfffffff98c1fffff, 0xc8f7bc6f7bdef1bf, 0xfffffffffffff37b,
        0xfffffffe609bffff, 0xf23def1bdef7bc4f, 0xfffffffffffffcde, 0xffffffff84c6ffff,
        0x91ef78c6f7bdef0b, 0xfffffffffffffff7, 0xfffff3183fffffff, 0xe47bde31bdef7bc6,
        0xfffffffffffffffd, 0x3ffffcc137ffffff, 0x791ef78c6f7bdef1, 0xffffffffffffffff,
        0x2fffff098dffffff, 0xc8f78c6f7bdef7bc, 0xfffffffffffffffc, 0x13ff307fffffffff,
        0x323de31bdef7bdef, 0xffffffffffffffff, 0xc2ffc26fffffffff, 0xd06f1bde37bdef7b,
        0xffffffffffffffff, 0xf10c1fffffffffff, 0xf41bc6f78def7bde, 0xffffffffffffffff,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x73000000000000, 0x0, 0x0, 0xe2800000000000, 0x0, 0x0,
        0x3c0400000000000, 0x0, 0x0, 0xf00100000000000, 0x0, 0x0, 0x1c00081000000000, 0x0, 0x0,
        0x3800000c00000000, 0x0, 0x0, 0x3000008c00000000, 0x0, 0x0, 0x3000001480000000])⟩

/-- The clauses of the refutation of the board 8_53. -/
def db8_53 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x12c8962) (.leaf 0x1498a42)) (.leaf 0x2931484963))
      (.fork (.fork (.leaf 0x235ea43) (.leaf 0xa4d)) (.leaf 0x46e235d0d1))) (.fork (.fork (.fork
      (.leaf 0x23631af) (.leaf 0x11ba)) (.leaf 0x46e235d0cf)) (.fork (.fork (.leaf 0x2372a4d)
      (.leaf 0xa42)) (.leaf 0x23711ae)))) (.fork (.fork (.fork (.fork (.leaf 0x21a10ce)
      (.leaf 0x11b1)) (.leaf 0x2931484965)) (.fork (.fork (.leaf 0x2362a43) (.leaf 0x11ae))
      (.leaf 0x46ea3610d1))) (.fork (.fork (.fork (.leaf 0x23771b9) (.leaf 0x11b9))
      (.leaf 0x46ea3610cf)) (.fork (.fork (.leaf 0x2376a4d) (.leaf 0x0)) (.leaf 0x23751b0)))))

end RACatalog.S4N0.RA2997
